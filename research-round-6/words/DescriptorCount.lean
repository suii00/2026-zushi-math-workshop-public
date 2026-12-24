import CountFactors

namespace SevenRuns

/-- A key identifies the literal word, irrespective of which window produced it. -/
structure Descriptor where
  color : Bool
  runs : List Nat
  deriving DecidableEq

def Descriptor.word (k : Descriptor) := expand k.color k.runs

def Descriptor.valid (k : Descriptor) : Prop := k.runs ≠ [] ∧ positive k.runs

theorem key_injective {a b : Descriptor} (ha : a.valid) (hb : b.valid)
    (h : a.word = b.word) : a = b := by
  obtain ⟨p, xs⟩ := a
  obtain ⟨q, ys⟩ := b
  cases xs with
  | nil => exact False.elim (ha.1 rfl)
  | cons x xs =>
    cases ys with
    | nil => exact False.elim (hb.1 rfl)
    | cons y ys =>
      change expand p (x::xs) = expand q (y::ys) at h
      have hp := first_symbol p x xs (ha.2 x (by simp))
      have hq := first_symbol q y ys (hb.2 y (by simp))
      rw [h,hq] at hp
      have eq : q=p := Option.some.inj hp
      subst q
      have := descriptor_injective p (x::xs) (y::ys) ha.2 hb.2 h
      simp_all

/-- Count selected run descriptors from any number of windows without
identifying equal Parikh vectors or counting different occurrences twice. -/
theorem descriptor_family_bound (w : List Bool) (keys : List Descriptor)
    (hn : keys.Nodup) (hv : ∀ k ∈ keys, k.valid)
    (factor : ∀ k ∈ keys, ∃ pre x y post : List Bool,
      w=pre++(x++y)++post ∧ k.word=x++y ∧ x.Perm y ∧ 0<x.length) :
    keys.length ≤ (squareFactors w).length := by
  have unique : (keys.map Descriptor.word).Nodup := by
    clear factor
    induction keys with
    | nil => simp
    | cons k tail ih =>
      rw [List.map_cons,List.nodup_cons]
      have ht := List.nodup_cons.mp hn
      refine ⟨?_, ih ht.2 (fun a ha => hv a (by simp [ha]))⟩
      intro member
      obtain ⟨a, ha, equal⟩ := List.mem_map.mp member
      have same := key_injective (hv a (by simp [ha])) (hv k (by simp)) equal
      exact ht.1 (same ▸ ha)
  have occurs : ∀ s ∈ keys.map Descriptor.word, s ∈ squareFactors w := by
    intro s hs
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
    obtain ⟨pre,x,y,post,hw,hword,hperm,hx⟩ := factor k hk
    rw [hword]
    exact mem_of_factor w pre x y post hw hperm hx
  simpa using family_bound w (keys.map Descriptor.word) unique occurs

#print axioms key_injective
#print axioms descriptor_family_bound
end SevenRuns
