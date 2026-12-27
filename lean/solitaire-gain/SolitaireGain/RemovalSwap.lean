import SolitaireGain.Game

/-! A play with named batches of removals. The ordinary moves have arbitrary
inputs and one initially vacant output. All labels and multiplicities matter. -/

noncomputable section
open scoped Classical
open Finset

namespace EdgeLoss.Batch
variable {V : Type} {J D : Type*}

/-- The label may contain more information than the input set and landing site. -/
structure Board (V J : Type*) where
  take : J → Finset V
  put : J → V
  sep : ∀ i, put i ∉ take i

def Remove (a s t : Finset V) : Prop :=
  a ⊆ s ∧ t = s \ a

variable (g : Board V J)

def Fire (j : J) (s t : Finset V) : Prop :=
  g.take j ⊆ s ∧ g.put j ∉ s ∧ t = insert (g.put j) (s \ g.take j)

/-- A segment consisting solely of ordinary moves. -/
inductive Run : Finset V → Multiset J → Finset V → Prop
  | nil (s) : Run s 0 s
  | snoc {s p t m j} (h : Run s m p) (f : Fire g j p t) : Run s (j ::ₘ m) t

variable {g} {s p q t a b : Finset V} {j : J} {m n : Multiset J}

theorem Run.trans (h : Run g s m p) (k : Run g p n t) : Run g s (m + n) t := by
  induction k with
  | nil => simpa
  | snoc _ f ih => rw [Multiset.add_cons]; exact ih.snoc f

theorem Run.cons (f : Fire g j s p) (k : Run g p n t) : Run g s (j ::ₘ n) t := by
  simpa only [Multiset.cons_add, zero_add] using ((Run.nil _).snoc f).trans k

lemma disjoint_swap (h : Remove a s p) (k : Remove b p t) :
    ∃ z, Remove b s z ∧ Remove a z t := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨hb, rfl⟩ := k
  refine ⟨s \ b, ⟨?_, rfl⟩, ?_, ?_⟩ <;>
    simp only [Finset.subset_iff, Finset.ext_iff, mem_sdiff] at * <;> grind

lemma commute (f : Fire g j s p) (h : Remove b p t) (hb : g.put j ∉ b) :
    ∃ z, Remove b s z ∧ Fire g j z t := by
  obtain ⟨u, v, rfl⟩ := f
  obtain ⟨w, rfl⟩ := h
  refine ⟨s \ b, ⟨?_, rfl⟩, ?_, ?_, ?_⟩ <;>
    simp only [Finset.subset_iff, Finset.ext_iff, mem_sdiff, mem_insert] at * <;> grind

/-- Absorb a move into the next batch, retaining the disjointness needed to expand it. -/
lemma absorb (f : Fire g j s p) (h : Remove b p t) (hb : g.put j ∈ b) :
    Remove (b.erase (g.put j) ∪ g.take j) s t ∧
    (∀ x ∈ g.take j, x ∉ b) := by
  obtain ⟨u, v, rfl⟩ := f
  obtain ⟨w, rfl⟩ := h
  simp only [Remove, Finset.subset_iff, Finset.ext_iff, mem_sdiff,
    mem_insert, mem_union, mem_erase] at *
  grind

/-- After the swap the landing site need not be vacant. -/
lemma expand (hb : g.put j ∈ b) (hd : ∀ x ∈ g.take j, x ∉ b)
    (h : Remove (b.erase (g.put j) ∪ g.take j) s t) :
    (∃ z, Fire g j s z ∧ Remove b z t) ∨ (∃ z, Remove b s z ∧ Fire g j z t) := by
  obtain ⟨u, rfl⟩ := h
  by_cases c : g.put j ∈ s
  · right
    refine ⟨s \ b, ⟨?_, rfl⟩, ?_, ?_, ?_⟩ <;>
      simp only [Finset.subset_iff, Finset.ext_iff, mem_sdiff, mem_insert, mem_union,
        mem_erase] at * <;> grind
  · left
    refine ⟨insert (g.put j) (s \ g.take j), ⟨?_, c, rfl⟩, ?_, ?_⟩ <;>
      simp only [Finset.subset_iff, Finset.ext_iff, mem_sdiff, mem_insert, mem_union,
        mem_erase] at * <;> grind

/-- Swap two adjacent batches, keeping every ordinary move. -/
theorem exchange (ha : Remove a s p) (h : Run g p m q) (hb : Remove b q t) :
    ∃ l i r u v w z, m = l + i + r ∧ Run g s l u ∧ Remove b u v ∧
      Run g v i w ∧ Remove a w z ∧ Run g z r t := by
  induction h generalizing b t with
  | nil =>
    obtain ⟨v, h₁, h₂⟩ := disjoint_swap ha hb
    exact ⟨0, 0, 0, s, v, v, t, by simp, .nil _, h₁, .nil _, h₂, .nil _⟩
  | @snoc y o m j _ f ih =>
    by_cases output : g.put j ∈ b
    · obtain ⟨k, hd⟩ := absorb f hb output
      obtain ⟨l,i,r,u,v,w,z,me,lu,cut,iw,wz,rt⟩ := ih k
      rcases expand output hd cut with ⟨d, step, rd⟩ | ⟨d, rd, step⟩
      · exact ⟨j ::ₘ l,i,r,d,v,w,z,by simp [me],lu.snoc step,rd,iw,wz,rt⟩
      · exact ⟨l,j ::ₘ i,r,u,d,w,z,by simp [me],lu,rd,Run.cons step iw,wz,rt⟩
    · obtain ⟨d,k,step⟩ := commute f hb output
      obtain ⟨l,i,r,u,v,w,z,me,lu,cut,iw,wz,rt⟩ := ih k
      exact ⟨l,i,j ::ₘ r,u,v,w,z,by simp [me],lu,cut,iw,wz,rt.snoc step⟩

variable (g) (batch : D → Finset V)

/-- Between consecutive batches, as well as at the ends, one can play
any legal segment consisting only of ordinary moves. -/
def Schedule : List D → Finset V → Multiset J → Finset V → Prop
  | [], s, m, t => Run g s m t
  | d :: ds, s, m, t => ∃ l r u v, m = l + r ∧ Run g s l u ∧
      Remove (batch d) u v ∧ Schedule ds v r t

variable {g batch} {w w' : List D}

theorem Schedule.before (hp : Run g s m p) (h : Schedule g batch w p n t) :
    Schedule g batch w s (m+n) t := by
  cases w with
  | nil => exact hp.trans h
  | cons d ds =>
    obtain ⟨l,r,u,v,me,f,k,rest⟩ := h
    exact ⟨m+l,r,u,v,by rw [me, add_assoc],hp.trans f,k,rest⟩

theorem Schedule.swap {d e : D} (h : Schedule g batch (d::e::w) s m t) :
    Schedule g batch (e::d::w) s m t := by
  obtain ⟨a,m₁,p₁,p₂,eq₁,left,h₁,b,m₂,p₃,p₄,eq₂,mid,h₂,right⟩ := h
  obtain ⟨l,i,r,u,v,x,y,me,lu,cut,ix,xy,rp⟩ := exchange h₁ mid h₂
  exact ⟨a+l,i+(r+m₂),u,v,by simp only [eq₁,eq₂,me,add_assoc],
    left.trans lu,cut,i,r+m₂,x,y,rfl,ix,xy,Schedule.before rp right⟩

/-- Any permutation of the batch labels is possible with the same endpoints
and the same multiset m of ordinary move labels. -/
theorem Schedule.permute (h : Schedule g batch w s m t) (perm : w.Perm w') :
    Schedule g batch w' s m t := by
  induction perm generalizing s m with
  | nil => exact h
  | cons _ _ ih =>
    obtain ⟨l,r,u,v,me,f,k,rest⟩ := h
    exact ⟨l,r,u,v,me,f,k,ih rest⟩
  | swap => exact h.swap
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

variable (G : SimpleGraph V)

/-- Ordered triples keep track even of which peg was jumped over. -/
abbrev Directed (G : SimpleGraph V) :=
  {p : V × V × V // G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ p.1 ≠ p.2.2}

def solitaire : Board V (Directed G) where
  take i := {i.val.1, i.val.2.1}
  put i := i.val.2.2
  sep i := by simp [i.property.2.2.symm, i.property.2.1.ne.symm]

theorem fire_iff : Jump G s t ↔ ∃ j, Fire (solitaire G) j s t := by
  constructor
  · rintro ⟨x,y,z,e,f,hx,hy,hz,rfl⟩
    have ne : x ≠ z := by rintro rfl; contradiction
    refine ⟨⟨(x,y,z),e,f,ne⟩, ?_, hz, ?_⟩
    · simp only [solitaire,Finset.subset_iff,mem_insert,mem_singleton]
      grind
    · ext i
      simp [solitaire]
      grind
  · rintro ⟨⟨⟨x,y,z⟩,e,f,_⟩,sub,v,rfl⟩
    simp [solitaire] at sub v
    refine ⟨x,y,z,e,f,sub (by simp),sub (by simp),v,?_⟩
    ext i
    simp [solitaire]
    grind

open Relation

theorem run_iff : ReflTransGen (Jump G) s t ↔ ∃ m, Run (solitaire G) s m t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .nil _⟩
    | tail _ step ih =>
      obtain ⟨m, play⟩ := ih
      obtain ⟨j, f⟩ := (fire_iff G).mp step
      exact ⟨j ::ₘ m, play.snoc f⟩
  · rintro ⟨m, h⟩
    induction h with
    | nil => exact .refl
    | snoc _ f ih => exact ih.tail ((fire_iff G).mpr ⟨_, f⟩)

/-- Exactly two prescribed removals, with arbitrary ordinary segments. -/
def Two (a b s t : Finset V) : Prop :=
  ∃ u v w z, ReflTransGen (Jump G) s u ∧ Remove a u v ∧
    ReflTransGen (Jump G) v w ∧ Remove b w z ∧ ReflTransGen (Jump G) z t

theorem two_iff : Two G a b s t ↔ ∃ m, Schedule (solitaire G) id [a,b] s m t := by
  constructor
  · rintro ⟨u,v,w,z,hu,ha,hw,hb,hz⟩
    obtain ⟨l,left⟩ := (run_iff G).mp hu
    obtain ⟨i,mid⟩ := (run_iff G).mp hw
    obtain ⟨r,right⟩ := (run_iff G).mp hz
    exact ⟨l+(i+r),l,i+r,u,v,rfl,left,ha,i,r,w,z,rfl,mid,hb,right⟩
  · rintro ⟨_,l,_,u,v,_,left,ha,i,r,w,z,_,mid,hb,right⟩
    exact ⟨u,v,w,z,(run_iff G).mpr ⟨l,left⟩,ha,
      (run_iff G).mpr ⟨i,mid⟩,hb,(run_iff G).mpr ⟨r,right⟩⟩

theorem two_comm : Two G a b s t ↔ Two G b a s t := by
  rw [two_iff, two_iff]
  constructor <;> rintro ⟨m,h⟩ <;> exact ⟨m,h.swap⟩

/-- D removes the root x. U removes x and the chosen neighbour u.
We do not even need the adjacency for the identity. -/
theorem du_iff_ud (x u : V) :
    Two G {x} {x,u} s t ↔ Two G {x,u} {x} s t := two_comm G

end EdgeLoss.Batch
