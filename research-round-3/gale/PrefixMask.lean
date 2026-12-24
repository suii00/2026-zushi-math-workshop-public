import Std

namespace GaleWitness

/-- Inside one word, select the offsets of its set bits, least significant first. -/
def offsets (width word : Nat) := (List.range width).filter (word.testBit ·)

/-- Consecutive words describe disjoint intervals of prefix identifiers. -/
def selectedFrom (width first : Nat) : List Nat → List Nat
  | [] => []
  | w :: ws => (offsets width w).map (first + ·) ++ selectedFrom width (first + width) ws

def tally (width : Nat) (ws : List Nat) :=
  (ws.map (fun w => (offsets width w).length)).sum

theorem selected_length (width first : Nat) (ws : List Nat) :
    (selectedFrom width first ws).length = tally width ws := by
  induction ws generalizing first with
  | nil => rfl
  | cons w ws ih => simp [selectedFrom, tally, ih]

theorem tally_append (width : Nat) (xs ys : List Nat) :
    tally width (xs ++ ys) = tally width xs + tally width ys := by
  simp [tally, List.sum_append]

theorem selected_bounds {width first x : Nat} {ws : List Nat}
    (hx : x ∈ selectedFrom width first ws) : first ≤ x ∧ x < first + ws.length * width := by
  induction ws generalizing first with
  | nil => simp [selectedFrom] at hx
  | cons w ws ih =>
    simp only [selectedFrom, List.mem_append, List.mem_map] at hx
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    rcases hx with ⟨o, ho, rfl⟩ | h
    · have : o < width := List.mem_range.mp (List.mem_filter.mp ho).1
      omega
    · have := ih h
      omega

theorem selected_nodup (width first : Nat) (ws : List Nat) :
    (selectedFrom width first ws).Nodup := by
  induction ws generalizing first with
  | nil => exact List.Pairwise.nil
  | cons w ws ih =>
    apply List.nodup_append.mpr
    refine ⟨?_, ih _, ?_⟩
    · have h : (offsets width w).Nodup :=
        (List.nodup_range (n := width)).filter _
      exact h.map (first + ·) (by intro a b hab he; apply hab; omega)
    · intro a ha b hb he
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
      have hlt : o < width := List.mem_range.mp (List.mem_filter.mp ho).1
      have hlow := (selected_bounds hb).1
      omega


/-- All sixteen column symbols are allowed in a low prefix. The width tag makes
leading or trailing zero columns unambiguous. -/
def oldPrefixes : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (List.range (16 ^ (n+1))).map (fun i => (n+1, i)) ++ oldPrefixes n

def oldCount : Nat → Nat
  | 0 => 0
  | n+1 => 16 ^ (n+1) + oldCount n

theorem old_length (n : Nat) : (oldPrefixes n).length = oldCount n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [oldPrefixes, oldCount, ih]

theorem width_le {n : Nat} {p : Nat × Nat} (hp : p ∈ oldPrefixes n) : p.1 ≤ n := by
  induction n with
  | zero => simp [oldPrefixes] at hp
  | succ n ih =>
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact Nat.le_refl _
    · exact Nat.le_succ_of_le (ih h)

theorem old_nodup (n : Nat) : (oldPrefixes n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    apply List.nodup_append.mpr
    refine ⟨?_, ih, ?_⟩
    · exact List.nodup_range.map (fun i => (n+1, i))
        (by intro a b h e; exact h (congrArg Prod.snd e))
    · intro a ha b hb he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      rw [← he] at hb
      have h := width_le hb
      exact Nat.not_succ_le_self _ h

def candidatePrefixes (ws : List Nat) : List (Nat × Nat) :=
  oldPrefixes 5 ++ (selectedFrom 1024 0 ws).map (fun i => (6, i))

theorem candidates_nodup (ws : List Nat) : (candidatePrefixes ws).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨old_nodup 5, ?_, ?_⟩
  · exact (selected_nodup 1024 0 ws).map (fun i => (6, i))
      (by intro a b h e; exact h (congrArg Prod.snd e))
  · intro a ha b hb he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    rw [he] at ha
    exact (by decide : ¬ 6 ≤ 5) (width_le ha)

theorem candidates_length (ws : List Nat) :
    (candidatePrefixes ws).length = 1118480 + tally 1024 ws := by
  have size : oldCount 5 = 1118480 := by decide
  simp [candidatePrefixes, old_length, selected_length, size]

end GaleWitness
