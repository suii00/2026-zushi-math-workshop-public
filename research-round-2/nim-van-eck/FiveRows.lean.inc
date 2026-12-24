private def rowEntries (a : Nat) : List Pos :=
  (List.range 12).flatMap fun b =>
  (List.range 12).flatMap fun c =>
  (List.range 12).map fun d => ⟨a,b,c,d⟩

private def validRow (a : Nat) : Bool :=
  (rowEntries a).all fun x =>
    decide (certificateValue x = if terminal x then true else (moves x).all (fun y => ! certificateValue y))

private theorem row_0 : validRow 0 = true := by decide +kernel

private theorem row_1 : validRow 1 = true := by decide +kernel

private theorem row_2 : validRow 2 = true := by decide +kernel

private theorem row_3 : validRow 3 = true := by decide +kernel

private theorem row_4 : validRow 4 = true := by decide +kernel

private theorem row_5 : validRow 5 = true := by decide +kernel

private theorem row_6 : validRow 6 = true := by decide +kernel

private theorem row_7 : validRow 7 = true := by decide +kernel

private theorem row_8 : validRow 8 = true := by decide +kernel

private theorem row_9 : validRow 9 = true := by decide +kernel

private theorem row_10 : validRow 10 = true := by decide +kernel

private theorem row_11 : validRow 11 = true := by decide +kernel

theorem certificate_valid : validTable certificateValue 11 = true := by
  unfold validTable boxPositions
  rw [List.all_flatMap]
  change (List.range 12).all validRow = true
  change ([0,1,2,3,4,5,6,7,8,9,10,11] : List Nat).all validRow = true
  simp only [List.all_cons, List.all_nil, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, Bool.and_self]
