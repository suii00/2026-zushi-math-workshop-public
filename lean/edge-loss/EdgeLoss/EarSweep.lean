module
public import EdgeLoss.StrictThird

@[expose] public section

/-! The two sweeps of EarThree.md. Vertex zero is the current hole,
so the two applications start at a or at the first new vertex. -/

namespace EdgeLoss.EarSweep

open Finset Relation StrictThird
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {A p q : Finset V}
  {f : ℕ → V} {n k : ℕ}

/-- Both the ordinary jump relation and the cost from StrictThird.
No operations at the distinguished root are needed. -/
structure Run (G : SimpleGraph V) (A p q : Finset V) (k : ℕ) : Prop where
  jumps : ReflTransGen (Jump G) p q
  play : ∀ x, Play G A x p q k
  size : p.card = q.card + k

private theorem Run.next {r : Finset V} (h : Run G A p q k)
    (hj : Jump G q r) (hr : r ⊆ A) : Run G A p r (k+1) := by
  refine ⟨h.jumps.tail hj, fun x => (h.play x).append (.jump hj hr), ?_⟩
  have hs := h.size
  obtain ⟨a,b,c,ab,_,ha,hb,hc,rfl⟩ := hj
  have ha' := card_erase_add_one ha
  have hb' := card_erase_add_one (show b ∈ q.erase a by simp [ab.ne',hb])
  rw [card_insert_of_notMem (by simp [hc])]
  omega

/-- A simple path need not be induced. Only its first n+1 vertices matter. -/
structure Segment (G : SimpleGraph V) (A : Finset V) (f : ℕ → V) (n : ℕ) : Prop where
  inside : ∀ i ≤ n, f i ∈ A
  inj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j
  link : ∀ i < n, G.Adj (f i) (f (i+1))

theorem Segment.shorten (h : Segment G A f n) (le : k ≤ n) :
    Segment G A f k where
  inside i hi := h.inside i (hi.trans le)
  inj i hi j hj := h.inj i (hi.trans le) j (hj.trans le)
  link i hi := h.link i (hi.trans_le le)

/-- Each jump extends the treated segment by exactly two vertices.
The last two sites become vacant. Outside pegs and holes are unchanged. -/
theorem pairs (h : Segment G A f (2*k)) (board : p ⊆ A)
    (hole : f 0 ∉ p) (full : ∀ i, 0 < i → i ≤ 2*k → f i ∈ p) :
    ∃ q, Run G A p q k ∧ q ⊆ A ∧
      (∀ i ≤ 2*k, f i ∈ q ↔ i < 2*k ∧ i % 2 = 0) ∧
      (∀ x, (∀ i ≤ 2*k, x ≠ f i) → (x ∈ q ↔ x ∈ p)) := by
  induction k with
  | zero =>
    refine ⟨p, ⟨.refl, fun _ => .nil p, by simp⟩, board, ?_, fun _ _ => Iff.rfl⟩
    intro i hi
    have : i = 0 := by omega
    simp [this, hole]
  | succ k ih =>
    obtain ⟨q,run,hq,inside,outside⟩ :=
      ih (h.shorten (by omega)) (fun i hi hj => full i hi (by omega))
    have avail (i : ℕ) (hi : 2*k < i) (hj : i ≤ 2*(k+1)) : f i ∈ q := by
      apply (outside _ ?_).mpr (full i (by omega) hj)
      intro j hle heq
      have := h.inj i hj j (by omega) heq
      omega
    have step : Jump G q (insert (f (2*k)) ((q.erase (f (2*k+2))).erase (f (2*k+1)))) :=
      ⟨f (2*k+2), f (2*k+1), f (2*k), (h.link (2*k+1) (by omega)).symm,
        (h.link (2*k) (by omega)).symm, avail _ (by omega) (by omega),
        avail _ (by omega) (by omega),
        fun hp => (lt_irrefl _ ((inside _ le_rfl).mp hp).1), rfl⟩
    have ok : insert (f (2*k)) ((q.erase (f (2*k+2))).erase (f (2*k+1))) ⊆ A :=
      insert_subset (h.inside _ (by omega))
        ((erase_subset _ _).trans ((erase_subset _ _).trans hq))
    refine ⟨_,run.next step ok,ok,?_,?_⟩
    · intro i hi
      have eq (j : ℕ) (hj : j ≤ 2*(k+1)) : f i = f j ↔ i = j :=
        ⟨h.inj _ hi _ hj, congrArg f⟩
      simp only [mem_insert,mem_erase,ne_eq,eq (2*k) (by omega),eq (2*k+1) (by omega),
        eq (2*k+2) (by omega)]
      by_cases old : i ≤ 2*k
      · rw [inside i old]
        omega
      · omega
    · intro x hx
      simp only [mem_insert,mem_erase,ne_eq,hx (2*k) (by omega),hx (2*k+1) (by omega),
        hx (2*k+2) (by omega),not_false_eq_true,true_and,false_or]
      exact outside x (fun i hi => hx i (by omega))


/-- On the swept segment the last site survives exactly for odd n. -/
def Live (n i : ℕ) : Prop :=
  (i < 2*(n/2) ∧ i % 2 = 0) ∨ (i = n ∧ n % 2 = 1)

theorem sweep (h : Segment G A f n) (board : p ⊆ A)
    (hole : f 0 ∉ p) (full : ∀ i, 0 < i → i ≤ n → f i ∈ p) :
    ∃ q, Run G A p q (n/2) ∧ q ⊆ A ∧
      (∀ i ≤ n, f i ∈ q ↔ Live n i) ∧
      (∀ x, (∀ i ≤ n, x ≠ f i) → (x ∈ q ↔ x ∈ p)) := by
  obtain ⟨q,run,hq,inside,outside⟩ :=
    pairs (h.shorten (show 2*(n/2) ≤ n by omega)) board hole
      (fun i hi hj => full i hi (by omega))
  refine ⟨q,run,hq,?_,fun x hx => outside x (fun i hi => hx i (by omega))⟩
  intro i hi
  unfold Live
  by_cases old : i ≤ 2*(n/2)
  · rw [inside i old]
    omega
  · have fresh : f i ∈ q := by
      apply (outside _ ?_).mpr (full i (by omega) hi)
      intro j hj heq
      have := h.inj _ hi _ (by omega) heq
      omega
    exact iff_of_true fresh (by omega)

theorem left (i : ℕ) (hi : i+1 < n) : Live (n+2) i ↔ Live n i := by
  unfold Live
  omega

theorem right (n i : ℕ) : Live (n+2) (i+2) ↔ Live n i := by
  unfold Live
  omega

theorem spaced (n i : ℕ) : ¬ (Live n i ∧ Live n (i+1)) := by
  unfold Live
  omega

/-- Vertices strictly between the two cuts. The sites at the cuts themselves
are retained to test the interface with the edited parts of the board. -/
def Middle (f : ℕ → V) (l r : ℕ) (v : V) : Prop :=
  ∃ i, l < i ∧ i < r ∧ f i = v

/-- After editing either end of the swept segment, the entire interior
can be omitted in the independence check. No assumptions are needed on
the external graph or on the occupation of the ends. -/
theorem stable_iff_ends {l r : ℕ} (hr : r ≤ n)
    (line : ∀ i, 0 < i → i < n → ∀ v, G.Adj (f i) v →
      v = f (i-1) ∨ v = f (i+1))
    (kept : ∀ i, l ≤ i → i ≤ r → (f i ∈ q ↔ Live n i)) :
    Stable G q ↔ Stable G (q.filter fun v => ¬ Middle f l r v) := by
  constructor
  · intro h a ha b hb
    exact h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  · intro h
    have no : ∀ a ∈ q, ∀ b ∈ q, G.Adj a b → ¬ Middle f l r a := by
      rintro a ha b hb adj ⟨i,hl,hi,rfl⟩
      have hot := (kept i hl.le hi.le).mp ha
      rcases line i (by omega) (by omega) b adj with rfl | rfl
      · have prev := (kept (i-1) (by omega) (by omega)).mp hb
        exact spaced n (i-1) ⟨prev,by rwa [show i-1+1 = i by omega]⟩
      · exact spaced n i ⟨hot, (kept (i+1) (by omega) (by omega)).mp hb⟩
    intro a ha b hb adj
    exact h a (mem_filter.mpr ⟨ha,no a ha b hb adj⟩)
      b (mem_filter.mpr ⟨hb,no b hb a ha adj.symm⟩) adj


private theorem add_safe {z : V} (hp : Stable G p)
    (hz : ∀ v ∈ p, ¬ G.Adj z v) : Stable G (insert z p) := by
  intro a ha b hb ab
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · exact ab.ne rfl
  · exact hz _ hb' ab
  · exact hz _ ha' ab.symm
  · exact hp _ ha' _ hb' ab

/-- The exceptional opening. All old neighbours z of a have two
private leaves. The old graph need not be connected or bipartite. -/
theorem compulsory {a : V} (ha : a ∈ A) (hp : p ⊆ A) (ind : Stable G p)
    (best : ∀ q ⊆ A, Stable G q → q.card ≤ p.card)
    (leaves : ∀ z ∈ A, G.Adj a z →
      ∃ t ∈ A, ∃ w ∈ A, t ≠ w ∧ G.Adj t z ∧ G.Adj w z ∧
      (∀ y ∈ A, G.Adj t y → y = z) ∧ (∀ y ∈ A, G.Adj w y → y = z)) :
    a ∈ p := by
  have none : ∀ z ∈ p, ¬ G.Adj a z := by
    intro z hz edge
    obtain ⟨t,ht,w,hw,ne,tz,wz,ts,ws⟩ := leaves z (hp hz) edge
    have hi : Stable G (p.erase z) :=
      fun _ hx _ hy => ind _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2
    have ht' : Stable G (insert t (p.erase z)) := by
      apply add_safe hi
      intro v hv tv
      exact (mem_erase.mp hv).1 (ts v (hp (mem_erase.mp hv).2) tv)
    have hw' : Stable G (insert w (insert t (p.erase z))) := by
      apply add_safe ht'
      intro v hv wv
      rcases mem_insert.mp hv with rfl | hv
      · exact tz.ne (ws _ ht wv)
      · exact (mem_erase.mp hv).1 (ws v (hp (mem_erase.mp hv).2) wv)
    have bound := best _ (insert_subset hw (insert_subset ht ((erase_subset _ _).trans hp))) hw'
    have ht0 : t ∉ p := fun h => ind t h z hz tz
    have hw0 : w ∉ p := fun h => ind w h z hz wz
    rw [card_insert_of_notMem (by simp [ne.symm,hw0]),
      card_insert_of_notMem (by simp [ht0])] at bound
    have := card_erase_add_one hz
    omega
  by_contra hn
  have h := best _ (insert_subset ha hp) (add_safe ind none)
  rw [card_insert_of_notMem hn] at h
  omega

end EdgeLoss.EarSweep
