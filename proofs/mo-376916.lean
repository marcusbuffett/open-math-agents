import OMAStatements.S_mo_376916
import Mathlib

open MeasureTheory Metric ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_376916.main := by
  intro E _ _ _ _ _
  constructor
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let f : ℝ → E := fun t ↦ t • v
    have hf : Measurable f := (continuous_id.smul continuous_const).measurable
    have hinj : Function.Injective f := smul_left_injective ℝ hv
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    refine ⟨(gaussianReal 0 1).map f, Measure.isProbabilityMeasure_map hf.aemeasurable, ?_⟩
    intro x
    rw [Measure.map_apply hf (measurableSet_singleton x)]
    by_cases hx : x ∈ range f
    · obtain ⟨t, rfl⟩ := hx
      have h : f ⁻¹' {f t} = {t} := by
        ext y
        exact ⟨fun hy ↦ hinj hy, fun hy ↦ congrArg f hy⟩
      rw [h, measure_singleton]
    · have h : f ⁻¹' {x} = ∅ := by
        ext t
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun ht ↦ hx ⟨t, ht⟩
      rw [h, measure_empty]
  · intro hinf μ g hg hμ
    obtain ⟨R, u, hR, hu, hsep⟩ := exists_seq_norm_le_one_le_norm_sub hinf
    let s : ℕ → Set E := fun n ↦ ball (u n) (1 / 2)
    have hd : Pairwise (fun m n ↦ Disjoint (s m) (s n)) := by
      intro m n hmn
      rw [Set.disjoint_left]
      intro x hx hy
      have hx' : dist x (u m) < 1 / 2 := hx
      have hy' : dist x (u n) < 1 / 2 := hy
      have h := dist_triangle (u m) x (u n)
      rw [dist_comm (u m) x, dist_eq_norm (u m)] at h
      linarith [hsep hmn]
    have hsub : (⋃ n, s n) ⊆ ball 0 (R + 1) := by
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      have hn' : dist x (u n) < 1 / 2 := hn
      have h := dist_triangle x (u n) 0
      rw [dist_zero_right (u n)] at h
      change dist x 0 < R + 1
      linarith [hu n]
    apply (hg (R + 1) (by linarith)).2.ne
    apply top_unique
    calc
      ⊤ = ∑' _ : ℕ, g (1 / 2) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (hg _ (by norm_num)).1.ne').symm
      _ = ∑' n, μ (s n) := by
        congr 1
        funext n
        exact (hμ (u n) (1 / 2) (by norm_num)).symm
      _ = μ (⋃ n, s n) := (measure_iUnion hd (fun _ ↦ measurableSet_ball)).symm
      _ ≤ μ (ball 0 (R + 1)) := measure_mono hsub
      _ = g (R + 1) := hμ _ _ (by linarith)
