import OMAStatements.S_mo_347353

open OMA.S_mo_347353

theorem OMA.solution : type_of% @OMA.S_mo_347353.main := by
  intro X I inst A g jets hj ha hchange
  let N := g * (g + 1) / 2
  let L : VectorBundleCore ℂ X ℂ I :=
    { baseSet := A.domain
      isOpen_baseSet := fun i => (A.chart i).open_source
      indexAt := A.chartAt
      mem_baseSet_at := A.mem_chartAt
      coordChange := fun i j x => A.jacobian i j x ^ N • ContinuousLinearMap.id ℂ ℂ
      coordChange_self := by
        intro i x hx v
        simp [A.jacobian_self i x hx]
      continuousOn_coordChange := fun i j =>
        ((A.continuousOn_jacobian i j).pow N).smul continuousOn_const
      coordChange_comp := by
        intro i j k x hx v
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [← mul_assoc, ← mul_pow, A.jacobian_comp i j k x hx] }
  let s (x : X) : L.Fiber x := wronskian jets (A.chartAt x) x
  have local_eq (i : I) (x : X) (hx : x ∈ A.domain i) :
      (L.localTriv i ⟨x, s x⟩).2 = wronskian jets i x := by
    exact (hchange (A.chartAt x) i x ⟨A.mem_chartAt x, hx⟩).symm
  refine ⟨L, s, rfl, fun _ _ _ _ => rfl, ?_, local_eq, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    apply (FiberBundle.continuousAt_section ℂ x).mpr
    let i := A.chartAt x
    have hi : A.domain i ∈ nhds x := (A.chart i).open_source.mem_nhds (A.mem_chartAt x)
    have h := ((hj i) x (A.mem_chartAt x)).continuousAt hi
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hi] with y hy
    exact local_eq i y hy
  · intro i
    refine AnalyticOnNhd.congr (A.chart i).open_target (ha i) ?_
    intro z hz
    exact (local_eq i _ ((A.chart i).map_target hz)).symm
  · intro i j
    have hfun : (fun z => L.coordChange i j ((A.chart i).symm z) 1) =
        (fun z => A.jacobian i j ((A.chart i).symm z) ^ N) := by
      funext z
      simp [L, smul_eq_mul]
    rw [hfun]
    exact (A.analytic_jacobian i j).fun_pow N
  · intro C i x hC
    rw [show wronskian (fun j y => C * jets j y) i x =
        C.det * wronskian jets i x from Matrix.det_mul _ _]
    exact ⟨rfl, by simp [hC]⟩
