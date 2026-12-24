import CountFactors
import FreeEnds

namespace SevenRuns.Free

abbrev rep (n : Nat) (p : Bool) := List.replicate n p
def half (p : Bool) (a b u : Nat) := rep u p ++ rep b (!p) ++ rep (a-u) p
def rot (p : Bool) (a b u : Nat) := half p a b u ++ half p a b u
def sand (p : Bool) (s b a t : Nat) := rep s p ++ rep b (!p) ++ rep a p ++ rep b (!p) ++ rep t p

private theorem join (x y : Nat) (p : Bool) (w : List Bool) :
    rep x p ++ (rep y p ++ w) = rep (x+y) p ++ w := by
  rw [← List.append_assoc,List.replicate_append_replicate]

theorem rotation_occurs (w pre post : List Bool) (p : Bool) (a b u s t : Nat)
    (hw : w=pre++sand p s b a t++post)
    (hp : 0<u) (ha : u≤a) (hl : u≤s) (hr : a-u≤t) :
    rot p a b u ∈ squareFactors w := by
  apply mem_of_factor w (pre++rep (s-u) p) _ _ (rep (t-(a-u)) p ++ post)
  · rw [hw]
    simp only [sand,half,List.append_assoc,join]
    congr 1
    have h₁ : s-u+u=s := by omega
    have h₂ : a-u+u=a := by omega
    have h₃ : a-u+(t-(a-u))=t := by omega
    simp only [h₁,h₂,h₃]
  · exact .refl _
  · simp [half];omega

private theorem runHead (p : Bool) (n : Nat) (w : List Bool) :
    headCount p (rep n p ++ (!p)::w) = n := by
  induction n with
  | zero => cases p <;> simp [headCount]
  | succ n ih => simp [List.replicate_succ,headCount,ih]

theorem run_index (p : Bool) (a b u : Nat) (hb : 0<b) : headCount p (rot p a b u)=u := by
  cases b with
  | zero => omega
  | succ b =>
    unfold rot half
    simp only [List.append_assoc]
    simp only [rep,List.replicate_succ (n:=b),List.cons_append]
    simp only [runHead]

theorem first (p : Bool) (a b u : Nat) (hu : 0<u) : (rot p a b u).head? = some p := by
  cases u with
  | zero => omega
  | succ u => simp [rot,half,List.replicate_succ]

theorem both (p : Bool) (a b u : Nat) (hb : 0<b) (hu : 0<u) :
    p ∈ rot p a b u ∧ (!p) ∈ rot p a b u := by
  have hp : p ∈ rep u p := List.mem_replicate.mpr ⟨by omega,rfl⟩
  have hq : (!p) ∈ rep b (!p) := List.mem_replicate.mpr ⟨by omega,rfl⟩
  simp [rot,half,List.mem_append,hp,hq]

def takeA (a s t : Nat) := min a (min s a + min t a + 1)
def zeroU (a s t i : Nat) := if i<min a s then i+1 else (a-takeA a s t)+i+1

private theorem maxCount (a s t i : Nat) (hi : i<takeA a s t) :
    0<zeroU a s t i ∧ zeroU a s t i≤a ∧
    (zeroU a s t i≤s ∨ a-zeroU a s t i ≤ t) := by
  unfold zeroU takeA at *; split <;> omega

private theorem uInj (a s t i j : Nat) (eq : zeroU a s t i=zeroU a s t j) : i=j := by
  unfold zeroU takeA at eq; split at eq <;> split at eq <;> omega

private theorem rotations_mem (s b a t : Nat) (i : Nat) (hi : i<takeA a s t) :
    rot false a b (zeroU a s t i) ∈ squareFactors (sevenWord s b a b a b t) := by
  obtain ⟨pos,fit,lef|rig⟩ := maxCount a s t i hi
  · apply rotation_occurs _ [] (rep b true ++ rep t false) false a b _ s a _ pos fit lef (by omega)
    simp [sevenWord,expand,sand,List.append_assoc]
  · apply rotation_occurs _ (rep s false ++ rep b true) [] false a b _ a t _ pos fit fit rig
    simp [sevenWord,expand,sand,List.append_assoc]

private theorem ones_mem (s b a t i : Nat) (hi : i<b) :
    rot true b a (i+1) ∈ squareFactors (sevenWord s b a b a b t) := by
  apply rotation_occurs _ (rep s false) (rep t false) true b a _ b b _ (by omega) (by omega) (by omega) (by omega)
  simp [sevenWord,expand,sand,List.append_assoc]

def unitSquare (p : Bool) (i : Nat) := rep (2*(i+1)) p

private theorem unit_mem (w pre post : List Bool) (n i : Nat) (p : Bool)
    (hw : w = pre ++ rep n p ++ post) (hi : i<n/2) :
    unitSquare p i ∈ squareFactors w := by
  have merge : rep (i+1) p ++ rep (i+1) p = unitSquare p i := by
    rw [List.replicate_append_replicate]; unfold unitSquare; congr 1; omega
  rw [← merge]
  apply mem_of_factor w pre _ _ (rep (n-2*(i+1)) p ++ post)
  · rw [hw];simp only [List.append_assoc,join];
    have eq : i+1+(i+1+(n-2*(i+1)))=n := by omega
    rw [eq]
  · exact .refl _
  · simp

private theorem zeroUnits (s b a t i : Nat) (hi : i<(max a (max s t))/2) :
    unitSquare false i ∈ squareFactors (sevenWord s b a b a b t) := by
  by_cases hs : s≥a ∧ s≥t
  · apply unit_mem _ [] (expand true [b,a,b,a,b,t]) s _ _ _ (by omega)
    simp [sevenWord,expand]
  by_cases ha : a≥s ∧ a≥t
  · apply unit_mem _ (rep s false ++ rep b true) (expand true [b,a,b,t]) a _ _ _ (by omega)
    simp [sevenWord,expand,List.append_assoc]
  · apply unit_mem _ (expand false [s,b,a,b,a,b]) [] t _ _ _ (by omega)
    simp [sevenWord,expand,List.append_assoc]

private theorem oneUnits (s b a t i : Nat) (hi : i<b/2) :
    unitSquare true i ∈ squareFactors (sevenWord s b a b a b t) := by
  apply unit_mem _ (rep s false) (expand false [a,b,a,b,t]) b _ _ _ hi
  simp [sevenWord,expand,List.append_assoc]


private theorem ndmap (f : Nat → List Bool) (n : Nat)
    (inj : ∀ i j, i<n → j<n → f i=f j → i=j) : ((List.range n).map f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append]
    apply List.nodup_append.mpr
    refine ⟨ih (fun i j hi hj h => inj i j (by omega) (by omega) h),by simp,?_⟩
    intro x hx y hy eq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have h := List.mem_range.mp hi
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at hy
    have := inj i n (by omega) (by omega) (eq.trans hy)
    omega

private theorem unitInjective (p q : Bool) (i j : Nat) (h : unitSquare p i=unitSquare q j) :
    p=q ∧ i=j := by
  have first' (c : Bool) (k : Nat) : (unitSquare c k).head?=some c := by
    change (List.replicate (2*(k+1)) c).head?=some c
    cases eq : 2*(k+1) with
    | zero => omega
    | succ n => simp [List.replicate_succ]
  have hh := congrArg List.head? h
  have sz := congrArg List.length h
  simp only [first',Option.some.injEq] at hh
  simp [unitSquare] at sz
  exact ⟨hh,by omega⟩

private theorem unlike (p q : Bool) (a b u i : Nat) (hb : 0<b) (hu : 0<u) :
    rot p a b u ≠ unitSquare q i := by
  intro h
  obtain ⟨hp,hn⟩ := both p a b u hb hu
  rw [h] at hp hn
  have e := (List.mem_replicate.mp hp).2
  have f := (List.mem_replicate.mp hn).2
  cases p <;> simp_all

/-- Arbitrary positive end runs, with arbitrary positive repeated internal
lengths. Counts distinct actual literal abelian square factors. -/
theorem arbitrary_ends (s b a t : Nat) (hs : 0<s) (hb : 0<b) (ha : 0<a) (ht : 0<t) :
    let w := sevenWord s b a b a b t
    w.length/4+1 ≤ (squareFactors w).length := by
  let w := sevenWord s b a b a b t
  let z := (List.range (takeA a s t)).map fun i => rot false a b (zeroU a s t i)
  let o := (List.range b).map fun i => rot true b a (i+1)
  let uz := (List.range ((max a (max s t))/2)).map (unitSquare false)
  let uo := (List.range (b/2)).map (unitSquare true)
  have ndz : z.Nodup := by
    apply ndmap
    intro i j hi hj eq
    apply uInj a s t
    have h := congrArg (headCount false) eq
    simpa only [run_index _ _ _ _ hb] using h
  have ndo : o.Nodup := by
    apply ndmap
    intro i j hi hj eq
    have h := congrArg (headCount true) eq
    simp only [run_index _ _ _ _ ha] at h
    omega
  have ndu (c : Bool) (n : Nat) : ((List.range n).map (unitSquare c)).Nodup := by
    apply ndmap
    intro i j _ _ eq
    exact (unitInjective _ _ _ _ eq).2
  have ns : (z++o).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨ndz,ndo,?_⟩
    intro x hx y hy eq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have h := congrArg List.head? eq
    have pos := (maxCount a s t i (List.mem_range.mp hi)).1
    simp [first _ _ _ _ pos, first _ _ _ _ (Nat.succ_pos j)] at h
  have us : (uz++uo).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨ndu _ _,ndu _ _,?_⟩
    intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact Bool.noConfusion (unitInjective _ _ _ _ eq).1
  have fam : ((z++o)++(uz++uo)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨ns,us,?_⟩
    intro x hx y hy eq
    rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
    all_goals obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    all_goals obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    all_goals apply unlike _ _ _ _ _ _ _ _ eq
    all_goals first | exact hb | exact ha | exact (maxCount a s t i (List.mem_range.mp hi)).1 | exact Nat.succ_pos i
  have mem : ∀ x ∈ ((z++o)++(uz++uo)), x ∈ squareFactors w := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (h|h)|(h|h)
    all_goals obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    · exact rotations_mem _ _ _ _ _ (List.mem_range.mp hi)
    · exact ones_mem _ _ _ _ _ (List.mem_range.mp hi)
    · exact zeroUnits _ _ _ _ _ (List.mem_range.mp hi)
    · exact oneUnits _ _ _ _ _ (List.mem_range.mp hi)
  have count := family_bound w _ fam mem
  simp only [z,o,uz,uo,List.length_append,List.length_map,List.length_range] at count
  have sz : w.length=2*a+3*b+s+t := by simp [w,sevenWord,expand]; omega
  change w.length/4+1 ≤ (squareFactors w).length
  rw [sz]
  have numeric := EndRuns.free_ends a b s t ha hb hs ht
  unfold EndRuns.rot3 EndRuns.unary at numeric
  unfold takeA at count
  omega

#print axioms arbitrary_ends
end SevenRuns.Free
