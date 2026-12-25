module

public import EdgeLoss.AssignedScore

@[expose] public section

/-!
# Sending a hole through a chain of components

The vertex of the complement used at an intermediate step need not be
isolated there. Only the two edges of the step and occupation matter.
-/

namespace EdgeLoss.Through
open SimpleGraph Finset Relation EdgeLoss.Complement
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {M : Finset (Fin n)}

/-- Start with a vacant h in M and full support S. The final holes R
are in the complement. The support omits h. -/
inductive Route (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) :
    Fin n → Finset (Fin n) → Finset (Fin n) → Prop
  | last {h x y : Fin n} (hm : h ∈ M) (xm : x ∉ M) (ym : y ∉ M)
      (xy : G.Adj y x) (xh : G.Adj x h) :
      Route G M h {x,y} {x,y}
  | pass {h x y : Fin n} {S R : Finset (Fin n)}
      (hm : h ∈ M) (xm : x ∉ M) (hy : h ≠ y) (fresh : h ∉ S) (clear : x ∉ S)
      (xy : G.Adj y x) (xh : G.Adj x h) (next : Route G M y S R) :
      Route G M h (insert x (insert y S)) (insert x R)

theorem play {h : Fin n} {S R P : Finset (Fin n)} (r : Route G M h S R)
    (full : S ⊆ P) (vacant : h ∉ P) :
    R ⊆ Mᶜ ∧ R ⊆ S ∧
      ReflTransGen (Jump G) P (insert h (P \ R)) := by
  induction r generalizing P with
  | @last h x y hm xm ym xy xh =>
    have xp := full (show x ∈ ({x,y} : Finset _) by simp)
    have yp := full (show y ∈ ({x,y} : Finset _) by simp)
    refine ⟨?_,Subset.rfl,ReflTransGen.single
      (jump_fin.mpr ⟨y,x,h,xy,xh,yp,xp,vacant,?_⟩)⟩
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      exact mem_compl.mpr (by grind)
    · ext a
      simp only [mem_insert,mem_sdiff,mem_erase,mem_singleton]
      tauto
  | @pass h x y S R hm xm hy fresh clear xy xh next ih =>
    let T := insert h ((P.erase y).erase x)
    have xp : x ∈ P := full (mem_insert_self _ _)
    have yp : y ∈ P := full (mem_insert_of_mem (mem_insert_self _ _))
    have jump : Jump G P T := jump_fin.mpr ⟨y,x,h,xy,xh,yp,xp,vacant,rfl⟩
    have yS : y ∉ S := by cases next <;> simp_all <;> grind
    have st : S ⊆ T := by
      intro a ha
      have ap : a ∈ P := full (mem_insert_of_mem (mem_insert_of_mem ha))
      simp only [T,mem_insert,mem_erase]
      grind
    obtain ⟨out,sub,path⟩ := ih st (by simp [T,hy.symm])
    refine ⟨insert_subset (mem_compl.mpr xm) out,?_,?_⟩
    · exact insert_subset_insert x (sub.trans (subset_insert _ _))
    have eq : insert y (T \ R) = insert h (P \ insert x R) := by
      have hr : h ∉ R := fun h' => fresh (sub h')
      have ne := xy.ne
      ext a
      simp only [T,mem_insert,mem_sdiff,mem_erase]
      grind
    rw [← eq]
    exact path.head jump

/-- The two sides are independent. Each hole on the target side,
apart from at most e holes, has a distinct occupied neighbour. -/
def Prepared (G : SimpleGraph (Fin n)) (M : Finset (Fin n))
    (h : Fin n) (e : ℕ) : Prop :=
  ∃ P X L : Finset (Fin n), ReflTransGen (Jump G) (univ.erase h) (P ∪ X) ∧
    P ⊆ M ∧ X ⊆ Mᶜ ∧ G.IsIndepSet (X : Set (Fin n)) ∧
    L ⊆ X ∧ Assigned G M P L ∧ M.card ≤ P.card + L.card + e

/-- A bound on each side of reachable bipartite positions suffices. -/
def Side (G : SimpleGraph (Fin n)) (h : Fin n) (r : ℕ) : Prop :=
  ∀ A B : Finset (Fin n), G.IsIndepSet (A : Set (Fin n)) →
    G.IsIndepSet (B : Set (Fin n)) → Disjoint A B →
    ReflTransGen (Jump G) (univ.erase h) (A ∪ B) →
    A.card ≤ r * withHole G h

theorem reduce {h : Fin n} {e r : ℕ} (hm : G.IsIndepSet (M : Set (Fin n)))
    (prep : Prepared G M h e) (bound : Side G h r) :
    2*M.card ≤ (3*r+1) * withHole G h + 2*e := by
  obtain ⟨P,X,L,start,ps,xs,xi,sub,ass,sz⟩ := prep
  have pi : G.IsIndepSet (P : Set (Fin n)) :=
    fun _ u _ v ne => hm (ps u) (ps v) ne
  have ds : Disjoint P X := disjoint_left.mpr fun _ hp hx => mem_compl.mp (xs hx) (ps hp)
  have pa := bound P X pi xi ds start
  have xa := bound X P xi pi ds.symm (by rwa [union_comm])
  obtain ⟨q,path,stop,cost⟩ := AssignedScore.double hm ps xs sub ass
  have fin : q.card ≤ withHole G h :=
    le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,start.trans path,stop⟩)
  rw [add_mul,one_mul,mul_assoc]
  omega

end EdgeLoss.Through
