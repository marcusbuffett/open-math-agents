import OMAStatements.S_mo_407425

open OMA.S_mo_407425
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_407425.main := by
  intro n P μ τ s k r i j rest
  have hpath (t : ℕ) (a b : Letter n) : pathWeight P t a b = (P ^ t) a b := by
    induction t generalizing a b with
    | zero => simp [pathWeight, Matrix.one_apply]
    | succ t ih =>
      simp only [pathWeight, ih, pow_succ', Matrix.mul_apply]
  have hobs (a : Letter n) (obs : List (ℕ × Letter n)) :
      afterObservation P (fun x => ∑ b, pathWeight P r x b * τ b) a obs =
        matrixObservations P (fun x => ∑ b, (P ^ r) x b * τ b) a obs := by
    induction obs generalizing a with
    | nil => simp [afterObservation, matrixObservations, hpath]
    | cons p tail ih =>
      obtain ⟨gap, next⟩ := p
      rw [afterObservation, matrixObservations, ih, hpath]
  constructor
  · rw [hobs]
    simp only [hpath]
  · simp only [hpath]
    intro _ h
    rw [mul_div_mul_right _ _ h.ne']
