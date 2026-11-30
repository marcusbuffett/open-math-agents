import OMAStatements.S_mo_302090

open ContinuousLinearMap MeasureTheory OMA.S_mo_302090

private theorem location_form (n m : ℕ) (f : E n → ℝ) (hf : Differentiable ℝ f)
    (L : E m →L[ℝ] E n) (θ u v : E m) :
    parameterForm f L θ u v = spatialForm f (L u) (L v) := by
  have hderiv (x : E n) :
      fderiv ℝ (fun a => f (x - L a)) θ =
        (fderiv ℝ f (x - L θ)).comp (-L) := by
    have hsub : HasFDerivAt (fun a => x - L a) (-L) θ := by
      have hd := (hasFDerivAt_const x θ).sub L.hasFDerivAt
      rw [zero_sub] at hd
      exact hd
    exact ((hf (x - L θ)).hasFDerivAt.comp θ hsub).fderiv
  unfold parameterForm spatialForm
  simp only [hderiv, comp_apply, neg_apply, map_neg, neg_mul_neg]
  simpa only [sub_eq_add_neg] using
    integral_add_right_eq_self (μ := (volume : Measure (E n)))
      (fun x => fderiv ℝ f x (L u) * fderiv ℝ f x (L v) / f x) (-L θ)

theorem OMA.solution : type_of% @OMA.S_mo_302090.main := by
  refine ⟨location_form, ?_⟩
  intro n f hf b hb θ
  simp only [location_form n n f hf, id_apply, spatialForm, ← pow_two]
  simp_rw [Finset.sum_div]
  exact (integral_finsetSum _ (fun i _ => hb i)).symm
