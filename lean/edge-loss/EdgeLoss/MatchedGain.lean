module

public import EdgeLoss.Complement

@[expose] public section

/-!
# Lifting scores from a bipartite subgraph

A matching on the occupied complement, with every edge incident to an
assigned peg, can be played directly. A maximal such matching leaves
the remaining assigned pegs independent. Only unassigned pegs not used
by this matching need be charged at the end.
-/

namespace EdgeLoss.Complement
open SimpleGraph Finset Relation Delivery
open scoped Classical

variable {n : ℕ} {H : SimpleGraph (Fin n)}
  {M P L J U : Finset (Fin n)} {k : ℕ}

/-- Play one edge, jumping over its assigned endpoint. -/
private theorem gain_one {x y : Fin n}
    (ps : P ⊆ M) (outside : L ∪ J ⊆ Mᶜ)
    (ass : Assigned H M P L)
    (xl : x ∈ L) (yv : y ∈ L ∪ J) (xy : H.Adj x y) :
    ∃ P' ⊆ M, P'.card = P.card + 1 ∧
      Assigned H M P' (L \ {x,y}) ∧
      Jump H (P ∪ L ∪ J) (P' ∪ (L \ {x,y}) ∪ (J \ {x,y})) := by
  obtain ⟨f, inj, holes⟩ := ass
  obtain ⟨inM,free,edge⟩ := holes x xl
  refine ⟨insert (f x) P, insert_subset inM ps, card_insert_of_notMem free, ?_, ?_⟩
  · have sub : L \ {x,y} ⊆ L := sdiff_subset
    refine ⟨f, inj.mono sub, ?_⟩
    intro v hv
    obtain ⟨inside,empty,adj⟩ := holes v (sub hv)
    refine ⟨inside,?_,adj⟩
    intro filled
    rcases mem_insert.mp filled with eq | mem
    · have ve := inj (sub hv) xl eq
      exact (mem_sdiff.mp hv).2 (by simp [ve])
    · exact empty mem
  · have xm := mem_compl.mp (outside (mem_union_left _ xl))
    have ym := mem_compl.mp (outside yv)
    have xp : x ∉ P := fun h => xm (ps h)
    have yp : y ∉ P := fun h => ym (ps h)
    have absent : f x ∉ L ∪ J := fun h => mem_compl.mp (outside h) inM
    refine ⟨y,x,f x,xy.symm,edge,by rw [union_assoc]; exact mem_union_right _ yv,
      by simp [xl],by rw [union_assoc]; simp [free,absent],?_⟩
    ext v
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton,mem_erase]
    grind

/-- The entire matching uses only the original assignments. -/
theorem gain_matching (ps : P ⊆ M) (outside : L ∪ J ⊆ Mᶜ)
    (ass : Assigned H M P L) (sub : U ⊆ L ∪ J)
    (paired : Paired (incidentGraph H L) U k) :
    ∃ P' ⊆ M, P'.card = P.card + k ∧
      Assigned H M P' (L \ U) ∧
      ReflTransGen (Jump H) (P ∪ L ∪ J) (P' ∪ (L \ U) ∪ (J \ U)) := by
  induction paired with
  | empty => exact ⟨P,ps,by simp,by simpa,by simp; exact .refl⟩
  | @step S j x y p e hx hy ih =>
    obtain ⟨xv,sub⟩ := insert_subset_iff.mp sub
    obtain ⟨yv,sv⟩ := insert_subset_iff.mp sub
    obtain ⟨P₁,p₁,eq₁,a₁,path⟩ := ih sv
    have out : (L \ S) ∪ (J \ S) ⊆ Mᶜ :=
      (union_subset_union sdiff_subset sdiff_subset).trans outside
    have xw : x ∈ (L \ S) ∪ (J \ S) := by simpa [mem_union, mem_sdiff, hx] using xv
    have yw : y ∈ (L \ S) ∪ (J \ S) := by simpa [mem_union, mem_sdiff, hy] using yv
    have key : ∃ P₂ ⊆ M, P₂.card = P₁.card + 1 ∧
        Assigned H M P₂ ((L \ S) \ {x,y}) ∧
        Jump H (P₁ ∪ (L \ S) ∪ (J \ S))
          (P₂ ∪ ((L \ S) \ {x,y}) ∪ ((J \ S) \ {x,y})) := by
      rcases e.2 with xl | yl
      · exact gain_one p₁ out a₁ (mem_sdiff.mpr ⟨xl,hx⟩) yw e.1
      · rw [pair_comm x y]
        exact gain_one p₁ out a₁ (mem_sdiff.mpr ⟨yl,hy⟩) xw e.1.symm
    obtain ⟨P₂,p₂,eq₂,a₂,step⟩ := key
    have eq (V : Finset (Fin n)) : V \ insert x (insert y S) = (V \ S) \ {x,y} := by
      ext v; simp only [mem_sdiff,mem_insert,mem_singleton]; tauto
    rw [eq L, eq J]
    exact ⟨P₂,p₂,by omega,a₂,path.tail step⟩



/-- A matching which leaves an independent set of assigned pegs suffices.
It need not be maximum. The original hole is fixed throughout. -/
theorem transfer {h : Fin n} (hm : H.IsIndepSet (M : Set (Fin n)))
    (ps : P ⊆ M) (outside : L ∪ J ⊆ Mᶜ) (lj : Disjoint L J)
    (ass : Assigned H M P L) (sub : U ⊆ L ∪ J)
    (paired : Paired (incidentGraph H L) U k)
    (li : H.IsIndepSet (↑(L \ U) : Set (Fin n)))
    (start : ReflTransGen (Jump H) (univ.erase h) (P ∪ L ∪ J)) :
    P.card + k ≤ withHole H h + (J \ U).card + matchNum (incidentGraph H (J \ U)) Mᶜ := by
  obtain ⟨P',ps',eq,ass',path⟩ := gain_matching ps outside ass sub paired
  have out : (L \ U) ∪ (J \ U) ⊆ Mᶜ :=
    (union_subset_union sdiff_subset sdiff_subset).trans outside
  obtain ⟨I,play,ind,dis,cnt⟩ := reuse hm ps' out
    ((lj.mono_left sdiff_subset).mono_right sdiff_subset) li ass'
  have contact : Contacts H M (J \ U) Mᶜ :=
    fun _ im _ bj _ ic _ =>
      ⟨out (mem_union_right _ bj), mem_compl.mpr (fun m => hm im m ic.ne ic)⟩
  obtain ⟨p,finish,stop,count⟩ := contact_play_on (G := incidentGraph H (J \ U)) ind dis contact
    (fun _ hx _ adj => ⟨adj, Or.inl hx⟩)
  have le : p.card ≤ withHole H h :=
    le_sup (f := Finset.card) (mem_filter.mpr
      ⟨mem_univ _, ((start.trans path).trans play).trans finish,stop⟩)
  omega

/-- Only unassigned pegs can incur the final matching penalty. -/
theorem score_bound {h : Fin n} (hm : H.IsIndepSet (M : Set (Fin n)))
    (ps : P ⊆ M) (outside : L ∪ J ⊆ Mᶜ) (lj : Disjoint L J)
    (ass : Assigned H M P L)
    (start : ReflTransGen (Jump H) (univ.erase h) (P ∪ L ∪ J)) :
    P.card + matchNum (incidentGraph H L) (L ∪ J) ≤
      withHole H h + J.card + matchNum (incidentGraph H J) Mᶜ := by
  obtain ⟨U,sub,pair⟩ := match_attained (incidentGraph H L) (L ∪ J)
  have li : H.IsIndepSet (↑(L \ U) : Set (Fin n)) := by
    intro x hx y hy _ edge
    obtain ⟨xl,xu⟩ := mem_sdiff.mp hx
    obtain ⟨yl,yu⟩ := mem_sdiff.mp hy
    have extra := pair.step (x := x) (y := y) ⟨edge,Or.inl xl⟩ xu yu
    have bad := extra.le_match (insert_subset (mem_union_left _ xl)
      (insert_subset (mem_union_left _ yl) sub))
    omega
  have price := transfer hm ps outside lj ass sub pair li start
  obtain ⟨V,vs,p⟩ := match_attained (incidentGraph H (J \ U)) Mᶜ
  have lift {W : Finset (Fin n)} {r : ℕ} (q : Paired (incidentGraph H (J \ U)) W r) :
      Paired (incidentGraph H J) W r := by
    induction q with
    | empty => exact .empty
    | step _ e hx hy ih =>
      exact ih.step ⟨e.1,e.2.imp (fun h => (mem_sdiff.mp h).1)
        (fun h => (mem_sdiff.mp h).1)⟩ hx hy
  have monotone := (lift p).le_match vs
  have nj := card_le_card (show J \ U ⊆ J from sdiff_subset)
  omega



/-- A partial play in a spanning bipartite subgraph can be used in H.
X covers the internal edges of the protected side A and Y those
of the other side. P denotes the occupied part of A. -/
theorem covered_score {h : Fin n} {A X Y : Finset (Fin n)}
    (hm : H.IsIndepSet (↑(A \ X) : Set (Fin n)))
    (hc : H.IsIndepSet (↑(Aᶜ \ Y) : Set (Fin n)))
    (ps : P ⊆ A) (outside : L ∪ J ⊆ Aᶜ) (lj : Disjoint L J)
    (ass : Assigned H A P L)
    (start : ReflTransGen (Jump H) (univ.erase h) (P ∪ L ∪ J)) :
    P.card ≤ withHole H h + J.card + 3*X.card + Y.card := by
  obtain ⟨f,inj,holes⟩ := ass
  let M := A \ X
  let R := P \ X
  let D := L.filter fun x => f x ∉ X
  let B := (L \ D) ∪ (P ∩ X)
  let K := J ∪ B
  have dl : D ⊆ L := filter_subset _ _
  have la (x) (hx : x ∈ L) := mem_compl.mp (outside (mem_union_left _ hx))
  have ja (x) (hx : x ∈ J) := mem_compl.mp (outside (mem_union_right _ hx))
  have rp : R ⊆ M := sdiff_subset_sdiff ps (Subset.refl X)
  have out : D ∪ K ⊆ Mᶜ := by
    intro v hv
    apply mem_compl.mpr
    simp only [K,B,M,mem_union,mem_sdiff,mem_inter] at hv ⊢
    grind
  have dk : Disjoint D K := by
    apply Finset.disjoint_left.mpr
    intro v hv
    have h₁ := disjoint_left.mp lj (dl hv)
    have h₂ : v ∉ P := fun h => la v (dl hv) (ps h)
    simp [K,B,h₁,h₂,hv]
  have good : Assigned H M R D := by
    refine ⟨f,inj.mono dl,?_⟩
    intro x hx
    obtain ⟨ha,hp,hadj⟩ := holes x (dl hx)
    exact ⟨mem_sdiff.mpr ⟨ha,(mem_filter.mp hx).2⟩,fun h => hp (mem_sdiff.mp h).1,hadj⟩
  have eq : R ∪ D ∪ K = P ∪ L ∪ J := by
    ext v
    simp only [R,K,B,mem_union,mem_inter,mem_sdiff]
    grind
  have score := score_bound (M := M) hm rp out dk good (eq.symm ▸ start)
  have small : B.card ≤ X.card := by
    have ls : L \ D ⊆ L := sdiff_subset
    have dis : Disjoint ((L \ D).image f) (P ∩ X) := by
      apply Finset.disjoint_left.mpr
      intro v hv h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact (holes u (ls hu)).2.1 (mem_inter.mp h).1
    have sub : (L \ D).image f ∪ (P ∩ X) ⊆ X := by
      apply union_subset _ inter_subset_right
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      by_contra empty
      exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨ls hu,empty⟩)
    have bound := card_le_card sub
    rw [card_union_of_disjoint dis,card_image_of_injOn (inj.mono ls)] at bound
    exact (card_union_le _ _).trans bound
  have paid : matchNum (incidentGraph H K) Mᶜ ≤ X.card + Y.card := by
    have key := incident_charge (M := M) (D := ∅) (U := Mᶜ)
      (P := X ∪ Y) (H := H) (J := K) (by simp) (by simp)
    have away (x) (hx : x ∈ Mᶜ) (h : x ∉ X ∪ Y) : x ∈ Aᶜ \ Y := by
      simp only [M,mem_compl,mem_sdiff,mem_union] at hx h ⊢
      tauto
    have cost := key (by
      intro x hx y hy edge
      by_contra! bad
      exact hc (away x (mem_inter.mp hx).2 bad.1) (away y hy bad.2) edge.ne edge)
    have zero := match_double H ∅
    simp only [card_empty] at zero
    have := card_union_le X Y
    omega
  have cnt : P.card ≤ R.card + X.card := by
    have := card_sdiff_add_card_inter P X
    have le := card_le_card (show P ∩ X ⊆ X from inter_subset_right)
    unfold R
    omega
  have bk : K.card ≤ J.card + B.card := card_union_le _ _
  omega



/-- Arithmetic step for deleting x + y vertices to obtain a bipartite
graph. The two transported scores and the connected graph bound are
hypotheses. The two sides have sizes a and b before deletion. -/
theorem odd_deletion {a b x y μ α f : ℕ}
    (first : 3*a + μ ≤ 3*(f+b+3*x+y))
    (second : 3*b + μ ≤ 3*(f+a+3*y+x))
    (cover : a+b ≤ α+μ+x+y)
    (general : 2*α+1 ≤ f+a+b) :
    α+1+3*Nat.dist (a-x) (b-y) ≤ 4*f+7*(x+y) := by
  unfold Nat.dist
  omega


end EdgeLoss.Complement
