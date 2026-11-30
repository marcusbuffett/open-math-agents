import OMAStatements.S_mo_266783

open OMA.S_mo_266783
open scoped BigOperators

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_266783.main := by
  intro K _ _ _
  let P : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + 1
  have hp : P.degree ≠ 0 := by
    have hd : P.degree = 2 := by
      dsimp [P]
      compute_degree <;> simp
    rw [hd]
    decide
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hp
  have hroot : a ^ 2 + a + 1 = 0 := by
    simpa [P, Polynomial.IsRoot] using ha
  have h2 : (2 : K) = 0 := by exact CharP.cast_eq_zero K 2
  have hsq : a ^ 2 = a + 1 := by linear_combination hroot - (a + 1) * h2
  have hcube : a ^ 3 = 1 := by linear_combination (a - 1) * hroot
  have ha₀ : a ≠ 0 := by
    intro h
    simp [h] at hroot
  have ha₁ : a ≠ 1 := by
    intro h
    have hh : (1 : K) + 1 = 0 := by simpa only [one_add_one_eq_two] using h2
    simp [h, hh] at hroot
  let p : Fin 2 → K := fun i => if i = 0 then a else 1
  let q : Fin 2 → K := fun _ => 1
  let f : MvPolynomial (Fin 2) K := X 0 ^ 2 + X 0 ^ 3
  let g : MvPolynomial (Fin 2) K := C (a + 1) * X 0 ^ 2 + C a * X 0 ^ 3
  have hfp : eval p f = a := by
    simp [p, f, hcube, hsq]
    linear_combination h2
  have hfq : eval q f = 0 := by
    simpa [q, f, one_add_one_eq_two] using h2
  have hgp : eval p g = 0 := by
    simp [p, g, hcube]
    rw [hsq]
    linear_combination hsq + (2 * a + 1) * h2
  have hgq : eval q g = 1 := by
    simp [q, g]
    linear_combination a * h2
  have hp0 : p 0 = a := if_pos rfl
  have hdelta (x : K) : (((a + 1) * x ^ 2 + a * x ^ 3) - (x ^ 2 + x ^ 3)) ^ 2 =
      (a + 1) * x ^ 4 + a * x ^ 6 := by
    linear_combination (x ^ 4 + x ^ 6) * hsq +
      (a * (a - 1) * x ^ 5 + (1 - a) * x ^ 6) * h2
  refine ⟨p, q, f, g, ?_, ?_, ?_, ?_, ?_, hfq, hgp, hfp ▸ ha₀, hgq ▸ one_ne_zero⟩
  · intro i
    by_cases hi : i = 0 <;> simp [p, q, ha₀, hi]
  · intro h
    exact ha₁ (by simpa [p, q] using congrFun h 0)
  · intro h
    rw [h, hgp] at hfp
    exact ha₀ hfp.symm
  · intro z
    rw [hfp]
    simp only [f, g, eval_add, eval_mul, eval_C, eval_pow, eval_X, hp0]
    rw [hdelta, div_pow, div_pow, hcube, div_one]
    have hinv : (a ^ 2)⁻¹ = a := by
      apply inv_eq_of_mul_eq_one_left
      linear_combination hcube
    rw [div_eq_mul_inv, hinv, ← hsq]
    ring
  · intro z
    rw [hgq, mul_one]
    simp only [f, g, q, eval_add, eval_mul, eval_C, eval_pow, eval_X, div_one]
    rw [← neg_sub, neg_sq, hdelta]
    ring
