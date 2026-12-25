module

public import EdgeLoss.TreeReplay

@[expose] public section

/-!
# Transporting a provider across one new root

A child sees a larger exterior consisting of the new root and the old
exterior. The requests of TreeWords.lift make a provider for the child
on that larger exterior. This includes setup jumps at the new root.
-/

namespace EdgeLoss.TreeReplay

open Finset Relation Sum TreeWords

variable {V W : Type} [DecidableEq W] {S T : Finset W} {w : Word}

def rootBoard (o : Bool) : Finset Unit := if o then {()} else ∅

def crown (o : Bool) (S : Finset W) := (rootBoard o).disjSum S

private def adjust (z o : Bool) : Word :=
  if o = z then [] else [if z then .F else .E]

private theorem prepare {A : SimpleGraph (Unit ⊕ W)} {o z : Bool}
    (h : Supply A () T S (adjust z o ++ w)) :
    ∃ U, ReflTransGen (Jump A) (crown o S) (crown z U) ∧ Supply A () T U w := by
  by_cases e : o = z
  · subst o
    exact ⟨S,.refl,by simpa [adjust] using h⟩
  cases o <;> cases z <;> try contradiction
  · change Supply A () T S (.F :: w) at h
    rw [Supply] at h
    obtain ⟨U,U',prep,req,rest⟩ := h
    refine ⟨U', (exterior (rootBoard false) prep).tail ?_, rest⟩
    cases req with
    | @fill _ p g xp pg hp hg =>
      refine ⟨_,_,_,pg.symm,xp.symm,by simp [hg],by simp [hp],by simp [rootBoard],?_⟩
      ext v
      cases v <;> simp [crown, rootBoard]
  · change Supply A () T S (.E :: w) at h
    rw [Supply] at h
    obtain ⟨U,U',prep,req,rest⟩ := h
    refine ⟨U', (exterior (rootBoard true) prep).tail ?_, rest⟩
    cases req with
    | @emit _ p g xp pg hp hg =>
      refine ⟨_,_,_,xp,pg,by simp [rootBoard],by simp [hp],by simp [hg],?_⟩
      ext v
      cases v <;> simp [crown, rootBoard]

/-- A provider for the lifted word handles the child's original requests
and leaves the new root exactly at its designated occupation. -/
theorem supply_lift {G : SimpleGraph (V ⊕ Unit ⊕ W)} {x : V} {o z : Bool}
    (edge : G.Adj (inl x) (inr (inl ())))
    (h : Supply (G.comap inr) () T S (TreeWords.lift z o w)) :
    Supply G x (crown z T) (crown o S) w := by
  induction w generalizing o S with
  | nil =>
    rw [show TreeWords.lift z o [] = adjust z o ++ [] by simp [TreeWords.lift, adjust]] at h
    obtain ⟨U,p,r⟩ := prepare h
    rw [Supply] at r ⊢
    exact p.trans (exterior (rootBoard z) r)
  | cons l w ih =>
    cases l with
    | F =>
      rw [show TreeWords.lift z o (.F :: w) = adjust true o ++ .S :: TreeWords.lift z false w
        by cases o <;> rfl] at h
      obtain ⟨U,p,r⟩ := prepare h
      rw [Supply] at r ⊢
      obtain ⟨B,C,q,req,rest⟩ := r
      refine ⟨_,_,p.trans (exterior (rootBoard true) q),?_,ih rest⟩
      cases req with
      | @send _ a xa ha =>
        rw [show crown false (B.erase a) =
            (((rootBoard true).disjSum B).erase (inr a)).erase (inl ()) by
          ext v
          cases v <;> simp [crown, rootBoard]]
        exact .fill edge xa (by simp [rootBoard]) (by simp [ha])
    | S =>
      rw [show TreeWords.lift z o (.S :: w) = adjust true o ++ TreeWords.lift z false w
        by cases o <;> rfl] at h
      obtain ⟨U,p,r⟩ := prepare h
      rw [Supply]
      refine ⟨_,_,p,?_,ih r⟩
      rw [show crown false U = (crown true U).erase (inl ()) by
        ext v
        cases v <;> simp [crown, rootBoard]]
      exact .send edge (by simp [crown, rootBoard])
    | E =>
      rw [show TreeWords.lift z o (.E :: w) = adjust true o ++ .R :: TreeWords.lift z false w
        by cases o <;> rfl] at h
      obtain ⟨U,p,r⟩ := prepare h
      rw [Supply] at r ⊢
      obtain ⟨B,C,q,req,rest⟩ := r
      refine ⟨_,_,p.trans (exterior (rootBoard true) q),?_,ih rest⟩
      cases req with
      | @receive _ a xa ha =>
        rw [show crown false (insert a B) =
            insert (inr a) (((rootBoard true).disjSum B).erase (inl ())) by
          ext v
          cases v <;> simp [crown, rootBoard]]
        exact .emit edge xa (by simp [rootBoard]) (by simp [ha])
    | R =>
      rw [show TreeWords.lift z o (.R :: w) = adjust false o ++ TreeWords.lift z true w
        by cases o <;> rfl] at h
      obtain ⟨U,p,r⟩ := prepare h
      rw [Supply]
      refine ⟨_,_,p,?_,ih r⟩
      rw [show crown true U = insert (inl ()) (crown false U) by
        ext v
        cases v <;> simp [crown, rootBoard]]
      exact .receive edge (by simp [crown, rootBoard])

/-- All the vertices of a forest and its prospective parent. The local
graph records the incidences at that parent as well. -/
def Children (H : SimpleGraph (V ⊕ Unit)) (P Q : Finset V) (w : Word) : Prop :=
  ∀ {W : Type} [DecidableEq W] {G : SimpleGraph (V ⊕ Unit ⊕ W)}
    {S T : Finset W} {o z : Bool},
    (∀ ⦃a b⦄, H.Adj a b → G.Adj (Sum.map id inl a) (Sum.map id inl b)) →
    Supply (G.comap inr) () T S (TreeWords.lift z o w) →
    ReflTransGen (Jump G) (P.disjSum (crown o S)) (Q.disjSum (crown z T))

/-- Closing the empty forest can set a single root to its desired state. -/
theorem Children.empty (H : SimpleGraph (V ⊕ Unit)) : Children H ∅ ∅ [] := by
  classical
  intro W d G S T o z _ h
  rw [show TreeWords.lift z o [] = adjust z o ++ [] by simp [TreeWords.lift, adjust]] at h
  obtain ⟨U,p,r⟩ := prepare h
  rw [Supply] at r
  exact exterior ∅ (p.trans (exterior (rootBoard z) r))

/-- View a realized subtree as the sole child of a new parent. -/
theorem Realizes.child {H : SimpleGraph V} {K : SimpleGraph (V ⊕ Unit)} {x : V}
    {P Q : Finset V} (h : Realizes H x P Q w)
    (edges : ∀ ⦃a b⦄, H.Adj a b → K.Adj (inl a) (inl b))
    (edge : K.Adj (inl x) (inr ())) : Children K P Q w := by
  intro W d G S T o z inc supply
  exact h (fun _ _ ab => inc (edges ab)) (supply_lift (inc edge) supply)

private theorem map_play {A B : Type} {G : SimpleGraph A} {K : SimpleGraph B}
    (f : A ↪ B) (edges : ∀ ⦃a b⦄, G.Adj a b → K.Adj (f a) (f b))
    {P Q : Finset A} (h : ReflTransGen (Jump G) P Q) :
    ReflTransGen (Jump K) (P.map f) (Q.map f) := by
  classical
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨a,b,c,ab,bc,ha,hb,hc,rfl⟩ := step
    apply ih.tail
    refine ⟨f a,f b,f c,edges ab,edges bc,(mem_map' f).mpr ha,(mem_map' f).mpr hb,
      mt (mem_map' f).mp hc,?_⟩
    rw [map_insert, map_erase, map_erase]

private theorem map_assoc {A B C : Type} (P : Finset A) (Q : Finset B) (S : Finset C) :
    (P.disjSum (Q.disjSum S)).map (Equiv.sumAssoc A B C).symm.toEmbedding =
      (P.disjSum Q).disjSum S := by
  ext v
  rw [mem_map_equiv]
  rcases v with (a|b)|c <;> simp

/-- The provider depends only on the exterior graph and the edges
from the root to the exterior. -/
theorem Supply.reindex {A B : Type} {G : SimpleGraph (A ⊕ W)} {K : SimpleGraph (B ⊕ W)}
    {x : A} {y : B} (h : Supply G x T S w)
    (root : ∀ ⦃a⦄, G.Adj (inl x) (inr a) → K.Adj (inl y) (inr a))
    (ext : ∀ ⦃a b⦄, G.Adj (inr a) (inr b) → K.Adj (inr a) (inr b)) :
    Supply K y T S w := by
  have mono : Jump (G.comap inr) ≤ Jump (K.comap inr) := by
    rintro _ _ ⟨a,b,c,ab,bc,rest⟩
    exact ⟨a,b,c,ext ab,ext bc,rest⟩
  induction w generalizing S with
  | nil => exact ReflTransGen.mono mono S T h
  | cons l w ih =>
    rw [Supply] at h ⊢
    obtain ⟨U,U',p,r,s⟩ := h
    refine ⟨U,U',ReflTransGen.mono mono S U p,?_,ih s⟩
    cases r with
    | fill e f a b => exact .fill (root e) (ext f) a b
    | send e a => exact .send (root e) a
    | emit e f a b => exact .emit (root e) (ext f) a b
    | receive e a => exact .receive (root e) a

/-- Close a forest by adjoining its parent as the root. -/
theorem Children.lift {H : SimpleGraph (V ⊕ Unit)} {P Q : Finset V}
    (h : Children H P Q w) (z o : Bool) :
    Realizes H (inr ()) (P.disjSum (rootBoard o)) (Q.disjSum (rootBoard z))
      (TreeWords.lift z o w) := by
  intro W d G S T inc supply
  let e := (Equiv.sumAssoc V Unit W).symm
  have edges : ∀ ⦃a b⦄, H.Adj a b →
      (G.comap e).Adj (Sum.map id inl a) (Sum.map id inl b) := by
    rintro (a|a) (b|b) ab <;> exact inc ab
  have r := h (G := G.comap e) (S := S) (T := T) (z := z) (o := o) edges
    (supply.reindex (fun _ a => a) (fun _ _ a => a))
  have s := map_play (K := G) e.toEmbedding (fun _ _ ab => ab) r
  simpa only [e, crown, map_assoc] using s

private theorem lift_append (w t : Word) (o z : Bool) :
    ∃ a, TreeWords.lift z o (w ++ t) =
      TreeWords.lift a o w ++ TreeWords.lift z a t := by
  induction w generalizing o with
  | nil => exact ⟨o,by simp [TreeWords.lift]⟩
  | cons l w ih =>
    obtain ⟨a,e⟩ := ih (decide (l = .R))
    refine ⟨a,?_⟩
    cases l <;> simp [TreeWords.lift] at e ⊢ <;> rw [e]

theorem Supply.split {G : SimpleGraph (V ⊕ W)} {x : V} {t : Word}
    (h : Supply G x T S (w ++ t)) : ∃ U, Supply G x U S w ∧ Supply G x T U t := by
  induction w generalizing S with
  | nil => exact ⟨S,by rw [Supply], h⟩
  | cons l w ih =>
    rw [List.cons_append, Supply] at h
    obtain ⟨A,B,p,r,s⟩ := h
    obtain ⟨U,u,v⟩ := ih s
    exact ⟨U,by rw [Supply]; exact ⟨A,B,p,r,u⟩,v⟩

private def swapAssoc (A B C : Type) : B ⊕ A ⊕ C ≃ (A ⊕ B) ⊕ C :=
  (Equiv.sumAssoc B A C).symm.trans
    (Equiv.sumCongr (Equiv.sumComm B A) (Equiv.refl C))

private theorem map_swapAssoc {A B C : Type} (P : Finset A) (Q : Finset B) (S : Finset C) :
    (Q.disjSum (P.disjSum S)).map (swapAssoc A B C).toEmbedding =
      (P.disjSum Q).disjSum S := by
  ext v
  rw [mem_map_equiv]
  rcases v with (a|b)|c <;> simp [swapAssoc]

/-- Play first on the left with the right fixed, then conversely. -/
private theorem both {A B C : Type} {G : SimpleGraph ((A ⊕ B) ⊕ C)}
    {P Q : Finset A} {R D : Finset B} {X Y Z : Finset C}
    (h : ReflTransGen (Jump (G.comap (Sum.map inl id))) (P.disjSum X) (Q.disjSum Y))
    (k : ReflTransGen (Jump (G.comap (Sum.map inr id))) (R.disjSum Y) (D.disjSum Z)) :
    ReflTransGen (Jump G) ((P.disjSum R).disjSum X) ((Q.disjSum D).disjSum Z) := by
  classical
  let e := swapAssoc A B C
  let f := (Equiv.sumAssoc A B C).symm
  have l : ReflTransGen (Jump ((G.comap e).comap inr)) (P.disjSum X) (Q.disjSum Y) := by
    rw [show (G.comap e).comap inr = G.comap (Sum.map inl id : A ⊕ C → _) by
      ext (a|a) (b|b) <;> rfl]
    exact h
  have r : ReflTransGen (Jump ((G.comap f).comap inr)) (R.disjSum Y) (D.disjSum Z) := by
    rw [show (G.comap f).comap inr = G.comap (Sum.map inr id : B ⊕ C → _) by
      ext (a|a) (b|b) <;> rfl]
    exact k
  have l' := map_play (K := G) e.toEmbedding (fun _ _ ab => ab)
    (exterior (G := G.comap e) R l)
  have r' := map_play (K := G) f.toEmbedding (fun _ _ ab => ab)
    (exterior (G := G.comap f) Q r)
  simp only [e, map_swapAssoc] at l'
  simp only [f, map_assoc] at r'
  exact l'.trans r'

/-- Concatenation of child words needs no extra request. The root state
at the cut is chosen by the left subword. -/
theorem Children.append {A B : Type} {H : SimpleGraph (A ⊕ Unit)}
    {K : SimpleGraph (B ⊕ Unit)} {L : SimpleGraph ((A ⊕ B) ⊕ Unit)}
    {P Q : Finset A} {R D : Finset B} {t : Word}
    (h : Children H P Q w) (k : Children K R D t)
    (left : ∀ ⦃a b⦄, H.Adj a b → L.Adj (Sum.map inl id a) (Sum.map inl id b))
    (right : ∀ ⦃a b⦄, K.Adj a b → L.Adj (Sum.map inr id a) (Sum.map inr id b)) :
    Children L (P.disjSum R) (Q.disjSum D) (w ++ t) := by
  intro W d G S T o z inc supply
  obtain ⟨a,e⟩ := lift_append w t o z
  rw [e] at supply
  obtain ⟨U,p,q⟩ := supply.split
  apply both (Y := crown a U)
  · apply h (o := o) (z := a)
    · rintro (i|i) (j|j) ij <;> exact inc (left ij)
    · exact p
  · apply k (o := a) (z := z)
    · rintro (i|i) (j|j) ij <;> exact inc (right ij)
    · exact q

end EdgeLoss.TreeReplay
