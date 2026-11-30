import OMAStatements.S_mo_387075

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_387075.main := by
  intro 𝕜 _ K _ _ P Q hP hPs hQ hQs C
  have hCs (x y : K) : ⟪C x, y⟫_𝕜 = ⟪x, C y⟫_𝕜 := by
    dsimp only [C]
    rw [hQs, hPs, hQs]
  refine ⟨hCs, ?_⟩
  constructor
  · intro hi x hx
    let u := P x
    let v := Q u
    have hv : C x = v := by simp only [C, hx, u, v]
    have hvv : Q v = v := hQ u
    have hself : ⟪u, u⟫_𝕜 = ⟪v, v⟫_𝕜 := calc
      ⟪u, u⟫_𝕜 = ⟪x, u⟫_𝕜 := by rw [show u = P x from rfl, hPs, hP]
      _ = ⟪x, v⟫_𝕜 := by rw [← hQs, hx]
      _ = ⟪x, C (C x)⟫_𝕜 := by rw [hi, hv]
      _ = ⟪v, v⟫_𝕜 := by rw [← hCs, hv]
    have huv : ⟪u, v⟫_𝕜 = ⟪v, v⟫_𝕜 := by
      rw [← hvv, ← hQs, hvv]
    have hvu : ⟪v, u⟫_𝕜 = ⟪v, v⟫_𝕜 := by rw [← hvv, hQs, hvv]
    have hzero : ⟪u - v, u - v⟫_𝕜 = 0 := by
      simp only [inner_sub_left, inner_sub_right, huv, hvu, hself, sub_self]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm
  · intro H x
    have H' (y : K) : Q (P (Q y)) = P (Q y) := H (Q y) (hQ y)
    change Q (P (Q (Q (P (Q x))))) = Q (P (Q x))
    rw [hQ, H' x, hP, H' x]
