import OMAStatements.S_mo_171634

open OMA.S_mo_171634
open scoped BigOperators

open Matrix ZMod AddChar Finset

private theorem phase_star {n : ℕ} [NeZero n] (a : ZMod n) :
    star (stdAddChar a) = stdAddChar (-a) := by
  change (starRingEnd ℂ) (stdAddChar a) = _
  rw [stdAddChar_apply, stdAddChar_apply, ← Circle.coe_inv_eq_conj, map_neg_eq_inv]

private theorem gram_entry {n : ℕ} [NeZero n] (a b c d i j : ZMod n) :
    ((weyl a b)ᴴ * weyl c d) i j =
      if i + a = j + c then stdAddChar (d * j - b * i) else 0 := by
  rw [Matrix.mul_apply, sum_eq_single (i + a)]
  · simp only [Matrix.conjTranspose_apply, weyl, eq_self, if_true]
    by_cases h : i + a = j + c
    · simp only [if_pos h, phase_star, ← map_add_eq_mul, sub_eq_neg_add]
    · simp [h]
  · intro k _ hk
    simp [Matrix.conjTranspose_apply, weyl, hk]
  · simp

private theorem weyl_unitary {n : ℕ} [NeZero n] (a b : ZMod n) :
    weyl a b ∈ Matrix.unitaryGroup (ZMod n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  change ((weyl a b)ᴴ * weyl a b) i j = (1 : Matrix (ZMod n) (ZMod n) ℂ) i j
  by_cases hij : i = j
  · subst j
    simp [gram_entry]
  · have h : ¬ i + a = j + a := fun he => hij (add_right_cancel he)
    simp [gram_entry, hij, h]

private theorem gram_trace {n : ℕ} [NeZero n] (a b c d : ZMod n) :
    ((weyl a b)ᴴ * weyl c d).trace = if a = c ∧ b = d then (n : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, gram_entry]
  by_cases hac : a = c
  · subst c
    simp only [true_and]
    simp_rw [← sub_mul]
    by_cases hbd : b = d
    · subst d
      simp
    · rw [if_neg hbd]
      have hn : d - b ≠ 0 := sub_ne_zero.mpr (fun he => hbd he.symm)
      exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n hn)
  · simp [hac]

theorem OMA.solution : type_of% @OMA.S_mo_171634.main := by
  intro n _ U hU
  have hu := Matrix.mem_unitaryGroup_iff'.mp hU
  change Uᴴ * U = 1 at hu
  refine ⟨fun p => mul_mem hU (weyl_unitary p.1 p.2), ?_⟩
  rintro ⟨a, b⟩ ⟨c, d⟩
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc Uᴴ U, hu, one_mul, gram_trace]
  simp
