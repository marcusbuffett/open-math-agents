import OMAStatements.S_mo_426463

theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  constructor
  · intro R _ h
    have ht (x y z : R) : x * y * z = -(x * y * z) := by
      calc
        x * y * z = -(z * (x * y)) := h _ _
        _ = -((z * x) * y) := by rw [mul_assoc]
        _ = -((-(x * z)) * y) := by rw [h z x]
        _ = (x * z) * y := by simp
        _ = x * (z * y) := mul_assoc _ _ _
        _ = x * (-(y * z)) := by rw [h z y]
        _ = -(x * y * z) := by rw [mul_neg, ← mul_assoc]
    have hh (x y z : R) : (x * y * z) + (x * y * z) = 0 := by
      nth_rw 1 [ht x y z]
      exact neg_add_cancel _
    refine ⟨hh, ?_⟩
    intro hf x y z l
    rw [hf _ (hh x y z)]
    induction l with
    | nil => rfl
    | cons a l ih => simpa only [List.foldl_cons, zero_mul] using ih
  · intro R _ h
    have hneg (x : R) : x = -x := by simpa using h x 1
    refine ⟨?_, fun x y => (h x y).trans (hneg _).symm⟩
    rw [show (2 : R) = 1 + 1 by norm_num]
    exact (eq_neg_iff_add_eq_zero).mp (hneg 1)
