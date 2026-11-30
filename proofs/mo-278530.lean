import OMAStatements.S_mo_278530

open MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_278530.main := by
  intro α E _ _ _ _ μ _ f s h
  have hs (n : ℕ) : Integrable (s n) μ := (s n).integrable_of_isFiniteMeasure
  have hclose := Metric.tendstoUniformly_iff.mp h 1 zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp hclose
  have hb : Integrable (fun x => ‖s N x‖ + 2) μ :=
    (hs N).norm.add (integrable_const 2)
  have hpoint (x : α) := h.tendsto_at x
  have hf : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hs n).1)
      (Eventually.of_forall hpoint)
  constructor
  · refine hb.mono' hf (Eventually.of_forall fun x => ?_)
    have hnorm := norm_le_norm_add_norm_sub (s N x) (f x)
    rw [← dist_eq_norm, dist_comm (s N x)] at hnorm
    linarith [hN N le_rfl x]
  · simp_rw [SimpleFunc.integral_eq_integral _ (hs _)]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖s N x‖ + 2)
    · exact Eventually.of_forall fun n => (hs n).1
    · filter_upwards [hclose] with n hn
      refine Eventually.of_forall fun x => ?_
      have hnorm := norm_le_norm_add_norm_sub (s N x) (s n x)
      rw [← dist_eq_norm, dist_comm (s N x)] at hnorm
      have hd := dist_triangle_left (s n x) (s N x) (f x)
      linarith [hn x, hN N le_rfl x]
    · exact hb
    · exact Eventually.of_forall hpoint
