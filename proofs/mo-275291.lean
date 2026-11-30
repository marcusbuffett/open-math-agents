import OMAStatements.S_mo_275291
import Mathlib

open Filter Metric Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_275291.main := by
  intro X H _ _ _ t₀ A B hB D hD T hDense hBound
  obtain ⟨M, hM, hMbound⟩ := hBound
  have hM₀ : ‖B t₀‖ ≤ M := hMbound.self_of_nhds
  have hinv (t : X) (u : D) : B t (T t u) = (u : H) := hB t _
  have hdiff (t : X) (u : D) : (B t - B t₀) (T t₀ u) = B t (T t₀ u - T t u) := by
    simp [map_sub, hinv]
  constructor
  · intro hcont y
    change Tendsto (fun t ↦ B t y) (𝓝 t₀) (𝓝 (B t₀ y))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall : 0 < ε / (4 * M) := div_pos hε (by positivity)
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp (hDense y) _ hsmall
    rw [dist_eq_norm] at hu
    have hlocal := Metric.tendsto_nhds.mp (hcont u) (ε / (2 * M)) (by positivity)
    filter_upwards [hMbound, hlocal] with t ht htu
    rw [dist_eq_norm] at htu ⊢
    have hleft : ‖B t (y - T t₀ u)‖ ≤ M * ‖y - T t₀ u‖ :=
      (B t).le_of_opNorm_le ht _
    have hright : ‖B t₀ (y - T t₀ u)‖ ≤ M * ‖y - T t₀ u‖ :=
      (B t₀).le_of_opNorm_le hM₀ _
    have hmid : ‖B t (T t₀ u - T t u)‖ ≤ M * ‖T t u - T t₀ u‖ := by
      rw [norm_sub_rev (T t u) (T t₀ u)]
      exact (B t).le_of_opNorm_le ht _
    have he : B t y - B t₀ y =
        B t (y - T t₀ u) + B t (T t₀ u - T t u) - B t₀ (y - T t₀ u) := by
      simp only [map_sub, hinv]
      abel
    rw [he]
    refine (norm_sub_le _ _).trans_lt ?_
    have ht' := norm_add_le (B t (y - T t₀ u)) (B t (T t₀ u - T t u))
    have h₁ := (lt_div_iff₀ (show 0 < 4 * M by positivity)).mp hu
    have h₂ := (lt_div_iff₀ (show 0 < 2 * M by positivity)).mp htu
    nlinarith
  · intro hrel
    change Tendsto B (𝓝 t₀) (𝓝 (B t₀))
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := ε / (2 * M)
    have hη : 0 < η := by dsimp [η]; positivity
    filter_upwards [hMbound, hrel η hη] with t ht hpert
    rw [dist_eq_norm]
    have hop : ‖B t - B t₀‖ ≤ M * η := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro y
      refine hDense.induction_on y ?_ ?_
      · exact isClosed_le (continuous_norm.comp (B t - B t₀).continuous)
          (continuous_const.mul continuous_norm)
      · intro u
        rw [hdiff]
        calc
          ‖B t (T t₀ u - T t u)‖ ≤ M * ‖T t u - T t₀ u‖ := by
            rw [norm_sub_rev (T t u) (T t₀ u)]
            exact (B t).le_of_opNorm_le ht _
          _ ≤ M * η * ‖T t₀ u‖ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hpert u) hM.le
    refine hop.trans_lt ?_
    dsimp [η]
    calc
      M * (ε / (2 * M)) = ε / 2 := by field_simp
      _ < ε := by linarith
