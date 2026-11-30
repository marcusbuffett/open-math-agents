import OMAStatements.S_mo_372332
import Mathlib

open OMA.S_mo_372332

open TopologicalSpace Set

private theorem cantorEmbedding (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] : Nonempty (E →ₗᵢ[ℝ] C(ℕ → Bool, ℝ)) := by
  let K : Set (WeakDual ℝ E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  have hc : IsCompact K := WeakDual.isCompact_closedBall _ _
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  haveI : Nonempty K := ⟨⟨0, by simp [K]⟩⟩
  haveI : MetrizableSpace K := WeakDual.metrizable_of_isCompact ℝ E K hc
  letI : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  obtain ⟨p, hpc, hps⟩ := exists_nat_bool_continuous_surjective_of_compact K
  let eval (x : E) : C(ℕ → Bool, ℝ) :=
    ⟨fun t => (p t).val x,
      (WeakDual.eval_continuous x).comp (continuous_subtype_val.comp hpc)⟩
  let f : E →ₗ[ℝ] C(ℕ → Bool, ℝ) :=
    { toFun := eval
      map_add' := by intro x y; ext t; exact map_add (p t).val x y
      map_smul' := by intro r x; ext t; exact map_smul (p t).val r x }
  refine ⟨⟨f, ?_⟩⟩
  intro x
  change ‖eval x‖ = ‖x‖
  apply le_antisymm
  · apply (ContinuousMap.norm_le (eval x) (norm_nonneg x)).mpr
    intro t
    let g := WeakDual.toStrongDual (p t).val
    have hg : ‖g‖ ≤ 1 := by
      have hh := (p t).property
      change g ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 at hh
      rwa [Metric.mem_closedBall, dist_zero_right] at hh
    change ‖g x‖ ≤ ‖x‖
    calc
      ‖g x‖ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
      _ ≤ ‖x‖ := by simpa using mul_le_mul_of_nonneg_right hg (norm_nonneg x)
  · obtain ⟨g, hg, hval⟩ := exists_dual_vector'' ℝ x
    change g x = ‖x‖ at hval
    let k : K := ⟨g.toWeakDual, by simpa [K, Metric.mem_closedBall, dist_zero_right] using hg⟩
    obtain ⟨t, ht⟩ := hps k
    have h := (eval x).norm_coe_le_norm t
    change ‖(p t).val x‖ ≤ ‖eval x‖ at h
    rw [ht] at h
    change ‖g x‖ ≤ ‖eval x‖ at h
    simpa only [hval, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)] using h

theorem OMA.solution : type_of% @OMA.S_mo_372332.main := by
  refine ⟨fun E _ _ _ => cantorEmbedding E, ?_⟩
  intro B _ _ _ _ j M _
  haveI : SeparableSpace (B ⧸ M) :=
    M.mkQ_surjective.denseRange.separableSpace M.continuous_mkQ
  obtain ⟨i⟩ := cantorEmbedding (B ⧸ M)
  let e := j.comp i
  exact ⟨e.toLinearMap.range, e.isometry.isClosedEmbedding.isClosed_range, ⟨e.equivRange⟩⟩
