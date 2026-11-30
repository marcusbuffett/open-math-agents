import OMAStatements.S_mo_449400

open Set MeasureTheory ContinuousLinearMap OMA.S_mo_449400

theorem OMA.solution : type_of% @OMA.S_mo_449400.main := by
  classical
  intro n F y hy huniq hcont hsep t ht
  have flowSep (i : Fin n) (x z : Fin n → ℝ) (hxz : x i = z i) :
      y t x i = y t z i := by
    let u (s : ℝ) (j : Fin n) := if j = i then y s z j else y s x j
    have hu : Solves F x u := by
      constructor
      · funext j
        by_cases hj : j = i
        · subst j
          simp [u, (hy z).1, hxz]
        · simp [u, hj, (hy x).1]
      · intro s hs
        apply hasDerivWithinAt_pi.mpr
        intro j
        by_cases hj : j = i
        · subst j
          have hF : F (u s) i = F (y s z) i := hsep i _ _ (by simp [u])
          simpa [u, hF] using (hasDerivWithinAt_pi.mp ((hy z).2 s hs) i)
        · have hF : F (u s) j = F (y s x) j := hsep j _ _ (by simp [u, hj])
          simpa [u, hj, hF] using (hasDerivWithinAt_pi.mp ((hy x).2 s hs) j)
    simpa [u] using (congrFun (huniq x u hu t ht) i).symm
  let axis (i : Fin n) (r : ℝ) (j : Fin n) := if j = i then r else 0
  let f (i : Fin n) (r : ℝ) := y t (axis i r) i
  have hf (i : Fin n) : Continuous (f i) := by
    have ha : Continuous (axis i) := continuous_pi fun j => by
      by_cases hj : j = i
      · simp only [axis, if_pos hj]; fun_prop
      · simpa only [axis, if_neg hj] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    exact (continuous_apply i).comp ((hcont t ht).comp ha)
  have hval (i : Fin n) (x : Fin n → ℝ) : f i (x i) = y t x i := by
    exact flowSep i _ _ (by simp [axis])
  let U (x : Fin n → ℝ) := ∑ i, ∫ r in (0 : ℝ)..x i, f i r
  refine ⟨U, fun x => HasFDerivAt.fun_sum fun i _ => ?_⟩
  have hd : HasDerivAt (fun b : ℝ => ∫ r in (0 : ℝ)..b, f i r) (f i (x i)) (x i) :=
    intervalIntegral.integral_hasDerivAt_right ((hf i).intervalIntegrable _ _)
      (hf i).aestronglyMeasurable.stronglyMeasurableAtFilter (hf i).continuousAt
  rw [← hval]
  exact hd.comp_hasFDerivAt x ((proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt)
