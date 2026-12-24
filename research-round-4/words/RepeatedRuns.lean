import CountFactors

namespace SevenRuns

private def block (p : Bool) (A B u : Nat) : List Bool :=
  List.replicate u p ++ List.replicate B (!p) ++ List.replicate (A-u) p

private def candidate (p : Bool) (A B i : Nat) : List Bool :=
  block p A B (i+1) ++ block p A B (i+1)

private def five (p : Bool) (A B : Nat) : List Bool :=
  List.replicate A p ++ List.replicate B (!p) ++ List.replicate A p ++
  List.replicate B (!p) ++ List.replicate A p

private theorem headRun (p : Bool) (n : Nat) (s : List Bool) :
    headCount p (List.replicate n p ++ (!p)::s) = n := by
  induction n with
  | zero => cases p <;> simp [headCount]
  | succ n ih => simp [List.replicate_succ,headCount,ih]

private theorem index_recovered (p : Bool) (A B i : Nat) (hb : 0<B) :
    headCount p (candidate p A B i) = i+1 := by
  cases B with
  | zero => omega
  | succ B =>
    unfold candidate block
    simp only [List.append_assoc]
    rw [List.replicate_succ (n := B)]
    simp only [List.cons_append, headRun]

private theorem starts_with (p : Bool) (A B i : Nat) :
    (candidate p A B i).head? = some p := by simp [candidate,block,List.replicate_succ]

private theorem five_contains (p : Bool) (A B u : Nat) (hu : u≤A) :
    five p A B = List.replicate (A-u) p ++ (block p A B u ++ block p A B u) ++
      List.replicate u p := by
  have h : List.replicate (A-u) p ++ List.replicate u p = List.replicate A p := by
    rw [List.replicate_append_replicate]; congr 1; omega
  have join (s : List Bool) :
      List.replicate (A-u) p ++ (List.replicate u p ++ s) = List.replicate A p ++ s := by
    rw [← List.append_assoc,h]
  simp only [five,block,List.append_assoc,join,h]

private theorem eligible (w pre post : List Bool) (p : Bool) (A B i : Nat)
    (h : w=pre++five p A B++post) (hi:i<A) :
    candidate p A B i ∈ squareFactors w := by
  have hh := five_contains p A B (i+1) (by omega)
  apply mem_of_factor w (pre++List.replicate (A-(i+1)) p) _ _
    (List.replicate (i+1) p ++ post)
  · rw [h,hh]
    simp only [List.append_assoc]
  · exact .refl _
  · simp [block]; omega

private def starts (p : Bool) (A B : Nat) : List (List Bool) :=
  (List.range A).map (candidate p A B)

private theorem distinct_starts (p : Bool) (A B : Nat) (hb : 0<B) :
    (starts p A B).Nodup := by
  unfold starts List.Nodup
  rw [List.pairwise_map]
  apply (List.nodup_range (n := A)).imp
  intro i j hij h
  have hh := congrArg (headCount p) h
  rw [index_recovered p A B i hb,index_recovered p A B j hb] at hh
  omega

/-- For a,b≥1, all a+b rotations of two whole periods are distinct ordinary
squares occurring in the word with runs a,b,a,b,a,b,a. -/
theorem equal_color_runs (a b : Nat) (ha : 0<a) (hb : 0<b) :
    a+b ≤ (squareFactors (sevenWord a b a b a b a)).length := by
  let w := sevenWord a b a b a b a
  let fam := starts false a b ++ starts true b a
  have hnd : fam.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨distinct_starts false a b hb,distinct_starts true b a ha,?_⟩
    intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    have h' := congrArg List.head? h
    simp only [starts_with] at h'
    contradiction
  have hmem : ∀ s ∈ fam, s ∈ squareFactors w := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
      apply eligible w [] (List.replicate b true ++ List.replicate a false)
        false a b i _ (List.mem_range.mp hi)
      simp [w, sevenWord, expand, five, List.append_assoc]
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
      apply eligible w (List.replicate a false) (List.replicate a false)
        true b a i _ (List.mem_range.mp hi)
      simp [w, sevenWord, expand, five, List.append_assoc]
  have h := family_bound w fam hnd hmem
  simpa [fam,starts,w] using h

theorem strict_equal_color_runs (a b : Nat) (ha : 0<a) (hb : 0<b) :
    let w := sevenWord a b a b a b a
    w.length/4+1 ≤ (squareFactors w).length := by
  have h := equal_color_runs a b ha hb
  dsimp only
  have sz : (sevenWord a b a b a b a).length=4*a+3*b := by
    simp [sevenWord,expand]; omega
  rw [sz]
  omega

#print axioms equal_color_runs
#print axioms strict_equal_color_runs
end SevenRuns
