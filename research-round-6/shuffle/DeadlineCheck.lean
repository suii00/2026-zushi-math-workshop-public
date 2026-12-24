import FIFOSoundness
import LeanCutCheck

namespace Shuffle.CutCheck

private theorem deadline_of_nonempty {k n i t a : Nat} {q w : Word}
    (h : InTime k n i t (a::q) w) : t+n ≤ k+2*i := by
  induction w generalizing i t with
  | nil => cases h
  | cons b w ih =>
    cases h with
    | skip _ rest => have := ih rest; omega
    | matchHead _ hd _ => exact hd

private theorem remove_head {k n i t a : Nat} {q w : Word}
    (h : InTime k n i t (a::q) w) : InTime k n (i+1) t q w := by
  induction w generalizing i t with
  | nil => cases h
  | cons b w ih =>
    cases h with
    | skip _ rest => exact .skip _ (ih rest)
    | matchHead _ _ rest => exact .skip _ rest

/-- Greedily spending the earliest matching letter preserves every viable
deadline-respecting embedding. Cuts rejected by this test cannot drain. -/
theorem greedy_complete {k n i t : Nat} {q w : Word}
    (h : InTime k n i t q w) : meetsDeadline q w (k+2*i-(t+n)) = true := by
  induction w generalizing q i t with
  | nil => cases h; rfl
  | cons b w ih =>
    cases q with
    | nil => rfl
    | cons a q =>
      have now := deadline_of_nonempty h
      by_cases eq : a=b
      · subst b
        have reduced : InTime k n (i+1) (t+1) q w := by
          cases h with
          | skip _ rest => exact remove_head rest
          | matchHead _ _ rest => exact rest
        have arithmetic : k+2*(i+1)-(t+1+n) = (k+2*i-(t+n))+1 := by omega
        simpa [meetsDeadline, arithmetic] using ih reduced
      · have later : InTime k n i (t+1) (a::q) w := by
          cases h with
          | skip _ rest => exact rest
          | matchHead _ _ _ => contradiction
        have ready := deadline_of_nonempty later
        have arithmetic : k+2*i-(t+n) = (k+2*i-(t+1+n))+1 := by omega
        simpa [meetsDeadline, eq, arithmetic] using ih later

theorem drains_passes {k : Nat} {q w : Word} (h : Drains k q w) :
    meetsDeadline q w (k-q.length) = true := by
  simpa using greedy_complete (lookahead_necessary h)

private theorem pad {k n i t : Nat} {q w : Word} (h : InTime k n i t q w)
    (suffix : Word) : InTime k n i t q (w++suffix) := by
  induction h with
  | nil => exact .nil
  | skip a _ ih => exact .skip a ih
  | matchHead a hd _ ih => exact .matchHead a hd ih

private theorem window {k n i t : Nat} {q w : Word} (h : InTime k n i t q w)
    (len : Nat) (bound : k+2*(i+q.length) ≤ n+t+len+1) :
    InTime k n i t q (w.take len) := by
  induction len generalizing q w i t with
  | zero =>
    cases q with
    | nil => exact .nil
    | cons a q =>
      have ready := deadline_of_nonempty h
      simp at bound
      omega
  | succ len ih =>
    cases h with
    | nil => exact .nil
    | skip a rest =>
      apply InTime.skip a
      exact ih rest (by omega)
    | matchHead a hd rest =>
      apply InTime.matchHead a hd
      apply ih rest
      simp at bound
      omega

/-- A completing continuation passes the executable check on its first
2*k-1 letters, including when that continuation ends early and is padded. -/
theorem drains_window {k : Nat} {q w : Word} (h : Drains k q w)
    (fits : q.length ≤ k) (suffix : Word) :
    meetsDeadline q ((w++suffix).take (2*k-1)) (k-q.length) = true := by
  have h₁ := pad (lookahead_necessary h) suffix
  have h₂ := window h₁ (2*k-1) (by omega)
  simpa using greedy_complete h₂

/-- Labels of a finite graph walk are expressed in the starting frame. -/
inductive Trace {V : Type} (edges : V → Nat → Nat → V → Prop) : V → V → Word → Prop
  | nil (v) : Trace edges v v []
  | cons {u v z c d w} (edge : edges u c d v) (rest : Trace edges v z w) :
      Trace edges u z (c :: w.map (fun x => (x+d)%4))

/-- Checking the finite future tables along individual edges covers every
graph walk, including short walks ending before the horizon. -/
theorem future_coverage {V : Type} {edges : V → Nat → Nat → V → Prop}
    (table : V → List Word) (H : Nat)
    (has : ∀ u, ∃ w ∈ table u, w.length=H)
    (closed : ∀ {u v c d}, edges u c d v → ∀ w ∈ table v,
      (c :: w.map (fun x => (x+d)%4)).take H ∈ table u)
    {a b : V} {w : Word} (path : Trace edges a b w) :
    ∃ tail, (w++tail).take H ∈ table a := by
  induction path with
  | nil v =>
    obtain ⟨pad,mem,len⟩ := has v
    exact ⟨pad, by simpa [List.nil_append,←len] using mem⟩
  | @cons u v z c d w edge rest ih =>
    obtain ⟨tail,mem⟩ := ih
    refine ⟨tail.map (fun x => (x+d)%4), ?_⟩
    have h := closed edge _ mem
    cases H with
    | zero => simpa using h
    | succ j =>
      simpa [List.map_take, List.take_take, List.map_append] using h

theorem table_detects_drain {V : Type} {edges : V → Nat → Nat → V → Prop}
    (table : V → List Word) (k : Nat)
    (has : ∀ u, ∃ w ∈ table u, w.length=2*k-1)
    (closed : ∀ {u v c d}, edges u c d v → ∀ w ∈ table v,
      (c :: w.map (fun x => (x+d)%4)).take (2*k-1) ∈ table u)
    {a b : V} {q w : Word} (path : Trace edges a b w) (run : Drains k q w)
    (fits : q.length ≤ k) :
    ∃ p ∈ table a, meetsDeadline q p (k-q.length) = true := by
  obtain ⟨tail,mem⟩ := future_coverage table (2*k-1) has closed path
  exact ⟨_,mem,drains_window run fits tail⟩

#print axioms drains_passes
#print axioms drains_window
#print axioms table_detects_drain
end Shuffle.CutCheck
