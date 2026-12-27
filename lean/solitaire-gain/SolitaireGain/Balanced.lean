import SolitaireGain.ExchangeCriterion

/-! A balanced multiset of unguarded, at most one-output Boolean actions
    can be scheduled once around a cycle. The initial state is existential.
    No reachability or choice of the initial state is assumed. -/

noncomputable section
namespace EdgeLoss.Batch.Cyclic
open scoped Classical
open Finset Local

abbrev Rule (V : Type*) := Finset V × Finset V
variable {V : Type*} {m n : Multiset (Rule V)} {s t : Finset V} {e j k : Rule V}

def ok (e : Rule V) := Disjoint e.1 e.2 ∧ e.2.card ≤ 1
def fire (e : Rule V) (s t : Finset V) :=
  e.1 ⊆ s ∧ Disjoint e.2 s ∧ t = (s \ e.1) ∪ e.2

def inputs (m : Multiset (Rule V)) := m.bind fun r => r.1.val
def outputs (m : Multiset (Rule V)) := m.bind fun r => r.2.val

@[simp] lemma inputs_cons : inputs (e ::ₘ m) = e.1.val + inputs m := by
  simp [inputs]

@[simp] lemma outputs_cons : outputs (e ::ₘ m) = e.2.val + outputs m := by
  simp [outputs]

lemma vu {p q : Finset V} (h : Disjoint p q) : (p ∪ q).val = p.val + q.val := by
  rw [← disjUnion_eq_union _ _ h, disjUnion_val]

lemma accounted (h : Chain fire s m t) : inputs m + t.val = outputs m + s.val := by
  induction h with
  | nil => rfl
  | @snoc p _ l r _ step ih =>
    obtain ⟨u, v, rfl⟩ := step
    have dis : Disjoint (p \ r.1) r.2 :=
      v.symm.mono_left sdiff_subset
    rw [inputs_cons, outputs_cons, vu dis]
    have hh : r.1.val + (p \ r.1).val = p.val := by
      rw [← vu (show Disjoint r.1 (p \ r.1) by simp [disjoint_left]; grind), union_sdiff_of_subset u]
    calc
      _ = r.2.val + (inputs l + (r.1.val + (p \ r.1).val)) := by ac_rfl
      _ = _ := by rw [hh, ih, add_assoc]

def cyclic (m : Multiset (Rule V)) := ∃ s, Chain fire s m s

/-- Expand one marked step in a schedule, wherever it occurs. -/
lemma expand (lift : ∀ {a b}, fire e a b → Chain fire a (j ::ₘ k ::ₘ 0) b)
    (h : Chain fire s m t) (eq : m = e ::ₘ n) : Chain fire s (j ::ₘ k ::ₘ n) t := by
  induction h generalizing n with
  | nil => simp at eq
  | @snoc _ _ l r prev step ih =>
    by_cases he : r = e
    · subst r
      obtain rfl := (Multiset.cons_inj_right e).mp eq
      simpa only [Multiset.add_cons, add_zero] using prev.trans (lift step)
    · have mem : e ∈ l := by
        have : e ∈ r ::ₘ l := by rw [eq]; simp
        simpa [Ne.symm he] using this
      obtain ⟨a, rfl⟩ := Multiset.exists_cons_of_mem mem
      rw [Multiset.cons_swap, Multiset.cons_inj_right] at eq
      subst n
      rw [Multiset.cons_swap k r, Multiset.cons_swap j r]
      exact (ih rfl).snoc step

lemma birth_expand {b : V} {p q : Finset V} (hb : b ∈ p) (hq : b ∉ q)
    (h : fire (p.erase b, q) s t) : Chain fire s ((∅, {b}) ::ₘ (p, q) ::ₘ 0) t := by
  by_cases a : b ∈ s
  · refine ((Chain.nil _).snoc (j := (p,q)) (u := (s \ p) ∪ q) ?_).snoc ?_
    all_goals
      simp only [fire, subset_iff, disjoint_left, Finset.ext_iff, mem_erase, mem_union,
        mem_sdiff, mem_singleton, notMem_empty] at *
      grind
  · refine Chain.cons (t := insert b s) ?_ ((Chain.nil _).snoc ?_)
    all_goals
      simp only [fire, subset_iff, disjoint_left, Finset.ext_iff, mem_erase, mem_union,
        mem_sdiff, mem_singleton, mem_insert, notMem_empty] at *
      grind

def arrow (a b : V) : Rule V := ({a}, {b})

lemma arrow_expand {a b c : V} (ab : a ≠ b) (bc : b ≠ c)
    (h : fire (arrow a c) s t) :
    Chain fire s (arrow a b ::ₘ arrow b c ::ₘ 0) t := by
  by_cases z : b ∈ s
  · refine ((Chain.nil _).snoc (j := arrow b c) (u := insert c (s.erase b)) ?_).snoc ?_
    all_goals
      simp only [fire, arrow, subset_iff, disjoint_left, Finset.ext_iff, mem_erase, mem_union,
        mem_sdiff, mem_singleton, mem_insert] at *
      grind
  · refine Chain.cons (t := insert b (s.erase a)) ?_ ((Chain.nil _).snoc ?_)
    all_goals
      simp only [fire, arrow, subset_iff, disjoint_left, Finset.ext_iff, mem_erase, mem_union,
        mem_sdiff, mem_singleton, mem_insert] at *
      grind

lemma detour {a b : V} (h : ¬ (a ∈ s ↔ b ∈ s)) :
    Chain fire s (arrow a b ::ₘ arrow b a ::ₘ 0) s := by
  by_cases z : a ∈ s
  · refine Chain.cons (t := insert b (s.erase a)) ?_ ((Chain.nil _).snoc ?_)
    all_goals
      simp only [fire, arrow, subset_iff, disjoint_left, Finset.ext_iff, mem_erase,
        mem_union, mem_sdiff, mem_singleton, mem_insert] at *
      grind
  · refine ((Chain.nil _).snoc (j := arrow b a) (u := insert a (s.erase b)) ?_).snoc ?_
    all_goals
      simp only [fire, arrow, subset_iff, disjoint_left, Finset.ext_iff, mem_erase,
        mem_union, mem_sdiff, mem_singleton, mem_insert] at *
      grind

/-- In a walk of transfers, either insert a back-and-forth pair
    at a cut, or neither endpoint is touched and we can set them. -/
lemma pair {a b : V} (ab : a ≠ b)
    (size : ∀ r ∈ m, r.1.card ≤ 1 ∧ r.2.card ≤ 1) (h : Chain fire s m t) :
    Chain fire s (arrow a b ::ₘ arrow b a ::ₘ m) t ∨
    Chain fire (insert a (s.erase b)) m (insert a (t.erase b)) := by
  induction h with
  | nil => exact .inr (.nil _)
  | @snoc p q l r _ step ih =>
    have small := size r (by simp)
    rcases ih (fun e he => size e (by simp [he])) with done | alt
    · left
      rw [Multiset.cons_swap (arrow b a) r, Multiset.cons_swap (arrow a b) r]
      exact done.snoc step
    by_cases hp : a ∈ p ↔ b ∈ p
    · by_cases hq : a ∈ q ↔ b ∈ q
      · right
        refine alt.snoc ?_
        simp only [card_le_one, fire, subset_iff, disjoint_left, Finset.ext_iff,
          mem_erase, mem_union, mem_sdiff, mem_insert] at step small hq ⊢
        grind
      · left
        rename_i first
        simpa only [Multiset.add_cons, add_zero] using (first.snoc step).trans (detour hq)
    · left
      rename_i first
      rw [Multiset.cons_swap (arrow b a) r, Multiset.cons_swap (arrow a b) r]
      exact (show Chain fire s (arrow a b ::ₘ arrow b a ::ₘ l) p by
        simpa only [Multiset.add_cons, add_zero] using first.trans (detour hp)).snoc step

lemma backtrack {a b : V} (ab : a ≠ b)
    (size : ∀ r ∈ m, r.1.card ≤ 1 ∧ r.2.card ≤ 1) (h : cyclic m) :
    cyclic (arrow a b ::ₘ arrow b a ::ₘ m) := by
  obtain ⟨s, hs⟩ := h
  rcases pair ab size hs with h | h
  · exact ⟨s,h⟩
  · refine ⟨insert a (s.erase b), ?_⟩
    have sep : ¬ (a ∈ insert a (s.erase b) ↔ b ∈ insert a (s.erase b)) := by
      simp [Ne.symm ab]
    simpa only [Multiset.add_cons, add_zero] using h.trans (detour sep)

lemma all_unary (h : ∀ e ∈ m, e.2.card ≤ 1 ∧ e.1 ≠ ∅) :
    (outputs m).card ≤ (inputs m).card ∧
    ((inputs m).card = (outputs m).card → ∀ r ∈ m, r.1.card = 1 ∧ r.2.card = 1) := by
  induction m using Multiset.induction_on with
  | empty => simp [inputs, outputs]
  | cons r l ih =>
    obtain ⟨b, a⟩ := h r (by simp)
    have a' := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr a)
    obtain ⟨le, one⟩ := ih fun e z => h e (by simp [z])
    simp only [inputs_cons, outputs_cons, Multiset.card_add, ← Finset.card_def]
    refine ⟨by omega, fun eq j z => ?_⟩
    rcases Multiset.mem_cons.mp z with rfl | z
    · omega
    · exact one (by omega) j z

lemma fetch {b : V} (h : b ∈ inputs m) : ∃ p q n, m = (p,q) ::ₘ n ∧ b ∈ p := by
  obtain ⟨⟨p,q⟩, hp, hb⟩ := Multiset.mem_bind.mp h
  obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hp
  exact ⟨p,q,n,rfl,hb⟩

@[simp] lemma sing (a : V) : ({a} : Finset V).val = a ::ₘ 0 := rfl
@[simp] lemma emp : (∅ : Finset V).val = 0 := rfl

lemma birth_case {b : V} (h : ∀ r ∈ m, ok r)
    (eq : inputs m = b ::ₘ outputs m)
    (ih : ∀ n : Multiset (Rule V), n.card ≤ m.card →
          (∀ r ∈ n, ok r) → inputs n = outputs n → cyclic n) :
    cyclic ((∅, {b}) ::ₘ m) := by
  obtain ⟨p,q,n,rfl,hb⟩ := fetch (m := m) (b := b) (by rw [eq]; simp)
  obtain ⟨d, small⟩ := h (p,q) (by simp)
  have hq : b ∉ q := disjoint_left.mp d hb
  have reduced : cyclic ((p.erase b, q) ::ₘ n) := by
    apply ih _ (by simp)
    · simp only [Multiset.mem_cons, forall_eq_or_imp] at h ⊢
      exact ⟨⟨d.mono_left (erase_subset _ _),small⟩,h.2⟩
    · have key : p.val = b ::ₘ (p.erase b).val := by
        rw [Finset.erase_val, Multiset.cons_erase hb]
      simp only [inputs_cons, outputs_cons, key, Multiset.cons_add,
        Multiset.cons_inj_right] at eq
      simpa only [inputs_cons, outputs_cons] using eq
  obtain ⟨s, hs⟩ := reduced
  exact ⟨s, expand (birth_expand hb hq) hs rfl⟩

lemma arrows_case {a b : V} (ab : a ≠ b)
    (h : ∀ r ∈ m, ok r) (one : ∀ r ∈ m, r.1.card = 1 ∧ r.2.card = 1)
    (eq : a ::ₘ inputs m = b ::ₘ outputs m)
    (ih : ∀ n : Multiset (Rule V), n.card ≤ m.card →
          (∀ r ∈ n, ok r) → inputs n = outputs n → cyclic n) :
    cyclic (arrow a b ::ₘ m) := by
  have hb : b ∈ a ::ₘ inputs m := by rw [eq]; simp
  obtain ⟨p,q,n,rfl,hb'⟩ := fetch (m := m) (b := b) (by simpa [Ne.symm ab] using hb)
  obtain ⟨e,f⟩ := one (p,q) (by simp)
  obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp e
  obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp f
  have bu : b = u := Finset.mem_singleton.mp hb'
  subst u
  have bc : b ≠ c := by simpa [ok] using h ({b},{c}) (by simp)
  simp only [inputs_cons, outputs_cons, sing, Multiset.cons_add, zero_add] at eq
  rw [Multiset.cons_swap, Multiset.cons_inj_right] at eq
  have hn : ∀ r ∈ n, ok r := fun r z => h r (by simp [z])
  by_cases ac : a = c
  · subst c
    have cy := ih n (by simp) hn ((Multiset.cons_inj_right a).mp eq)
    apply backtrack ab _ cy
    intro r z
    have rr := one r (by simp [z])
    omega
  · have cy : cyclic (arrow a c ::ₘ n) := by
      apply ih _ (by simp)
      · simp only [Multiset.mem_cons, forall_eq_or_imp]
        exact ⟨by simp [ok, arrow, ac],hn⟩
      · simpa only [inputs_cons, outputs_cons, arrow, sing,
          Multiset.cons_add, zero_add] using eq
    obtain ⟨s, hs⟩ := cy
    exact ⟨s, expand (arrow_expand ab bc) hs rfl⟩

theorem circulation (well : ∀ r ∈ m, ok r) : cyclic m ↔ inputs m = outputs m := by
  constructor
  · rintro ⟨s,h⟩
    exact add_right_cancel (accounted h)
  intro eq
  induction hsize : m.card using Nat.strong_induction_on generalizing m with
  | h z ih =>
    have small : ∀ n : Multiset (Rule V), n.card < m.card →
        (∀ r ∈ n, ok r) → inputs n = outputs n → cyclic n :=
      fun n lt hn en => ih n.card (by omega) hn en rfl
    by_cases empty : ∃ r ∈ m, r.1 = ∅
    · obtain ⟨⟨p,q⟩,hp,hq⟩ := empty
      change p = ∅ at hq
      subst p
      obtain ⟨l,rfl⟩ := Multiset.exists_cons_of_mem hp
      have bound : q.card ≤ 1 := (well (∅,q) (by simp)).2
      have tail : ∀ r ∈ l, ok r := fun r z => well r (by simp [z])
      by_cases nq : q = ∅
      · subst q
        have el : inputs l = outputs l := by simpa using eq
        obtain ⟨s,hs⟩ := small l (by simp) tail el
        exact ⟨s, hs.snoc (by simp [fire])⟩
      · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nq)
        obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp (show q.card = 1 by omega)
        exact birth_case tail (by simpa using eq) (fun n le => small n (by simp; omega))
    have one := (all_unary (m := m) (fun r u =>
      ⟨(well r u).2, fun h => empty ⟨r,u,h⟩⟩)).2 (congrArg Multiset.card eq)
    by_cases hn : m = 0
    · subst m; exact ⟨∅,.nil _⟩
    obtain ⟨⟨p,q⟩,hm⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hn)
    obtain ⟨l,rfl⟩ := Multiset.exists_cons_of_mem hm
    obtain ⟨pa, qb⟩ := one (p,q) (by simp)
    obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp pa
    obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp qb
    have ab : a ≠ b := by simpa [ok] using well ({a},{b}) (by simp)
    exact arrows_case ab (fun r z => well r (by simp [z])) (fun r z => one r (by simp [z]))
      (by simpa using eq) (fun n le => small n (by simp; omega))

end EdgeLoss.Batch.Cyclic
end
