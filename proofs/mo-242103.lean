import OMAStatements.S_mo_242103

open OMA.S_mo_242103
open scoped BigOperators

open Filter Set
open scoped Topology

private theorem frontier_infinite {K : Set ℂ} (hK : IsCompact K) (hi : K.Infinite) :
    (frontier K).Infinite := by
  by_contra! h
  have hc := h.countable.isConnected_compl_of_one_lt_rank
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num)
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hd : interior K ∩ Kᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun _ hx => hx.2 (interior_subset hx.1))
  have hcover : (frontier K)ᶜ ⊆ interior K ∪ Kᶜ := by
    rw [compl_frontier_eq_union_interior, hopen.interior_eq]
  have hsep := isPreconnected_iff_subset_of_disjoint.mp hc.2
    (interior K) Kᶜ isOpen_interior hopen hcover (by simp [hd])
  have hn : Kᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
    refine ⟨((max R 0 + 1 : ℝ) : ℂ), fun hz => ?_⟩
    have hb := hR hz
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
    linarith [le_max_left R 0]
  have hsub : (frontier K)ᶜ ⊆ Kᶜ := by
    rcases hsep with hsep | hsep
    · obtain ⟨z, hz⟩ := hn
      have hz' : z ∈ (frontier K)ᶜ := fun hzf => hz (hK.isClosed.frontier_subset hzf)
      exact False.elim (hz (interior_subset (hsep hz')))
    · exact hsep
  exact hi (h.subset (fun z hz => by
    by_contra hzf
    exact hsub hzf hz))

private theorem annihilates_eigenvector {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (φ : X →L[ℂ] ℂ) (hφ : QuasiNilpotentFunctional T φ)
    (μ : ℂ) (hμ : μ ≠ 0) (v : X) (hv : T v = μ • v) : φ v = 0 := by
  by_contra hne
  have hv0 : v ≠ 0 := fun h => hne (by simp [h])
  have hvpos := norm_pos_iff.mpr hv0
  have hpow (n : ℕ) : (T ^ n) v = μ ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]
  let c : ℝ := ‖φ v‖ / ‖v‖
  have hc : 0 < c := div_pos (norm_pos_iff.mpr hne) hvpos
  have hb (n : ℕ) : ‖μ‖ ^ n * c ≤ ‖φ.comp (T ^ n)‖ := by
    have h := (φ.comp (T ^ n)).le_opNorm v
    rw [ContinuousLinearMap.comp_apply, hpow, map_smul, norm_smul, norm_pow] at h
    change ‖μ‖ ^ n * (‖φ v‖ / ‖v‖) ≤ _
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hvpos).2 h
  have hl : Tendsto (fun n : ℕ => ‖μ‖ * c ^ (1 / (n : ℝ))) atTop (𝓝 ‖μ‖) := by
    have h := (Real.continuousAt_const_rpow (b := (0 : ℝ)) (ne_of_gt hc)).tendsto.comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Function.comp_def] using (tendsto_const_nhds (x := ‖μ‖)).mul h
  have hb' : ∀ᶠ n : ℕ in atTop, ‖μ‖ * c ^ (1 / (n : ℝ)) ≤ ‖φ.comp (T ^ n)‖ ^ (1 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h := Real.rpow_le_rpow (mul_nonneg (pow_nonneg (norm_nonneg _) _) hc.le) (hb n)
      (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [Real.mul_rpow (pow_nonneg (norm_nonneg _) _) hc.le,
      ← Real.rpow_natCast_mul (norm_nonneg _), mul_one_div_cancel hn', Real.rpow_one] at h
    exact h
  exact (norm_pos_iff.mpr hμ).not_ge (le_of_tendsto_of_tendsto hl hφ hb')

theorem OMA.solution : type_of% @OMA.S_mo_242103.main := by
  intro X _ _ _ T _ hpoint _ _ hinf _ _ _ _ hspan
  rintro ⟨φ, hne, hφ⟩
  have hf := frontier_infinite (spectrum.isCompact T) hinf
  have he : ((frontier (spectrum ℂ T)) \ {0}).Infinite := hf.sdiff (finite_singleton _)
  let e : ℕ ↪ ((frontier (spectrum ℂ T) \ {0}) : Set ℂ) := Set.Infinite.natEmbedding _ he
  let μ : ℕ → ℂ := fun n => (e n).val
  have hμ : Function.Injective μ := Subtype.coe_injective.comp e.injective
  have hμ' (n : ℕ) : μ n ∈ frontier (spectrum ℂ T) ∧ μ n ≠ 0 := by
    exact ⟨(e n).property.1, (e n).property.2⟩
  choose u hu using fun n => (hpoint (μ n) (hμ' n).1).exists_hasEigenvector
  have hli := Module.End.eigenvectors_linearIndependent' T.toLinearMap μ hμ u hu
  have htop := hspan u hli (fun n => ⟨μ n, hu n⟩)
  have hker : Submodule.span ℂ (range u) ≤ φ.ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨n, rfl⟩
    exact annihilates_eigenvector T φ hφ (μ n) (hμ' n).2 (u n) (hu n).apply_eq_smul
  have hk := Submodule.topologicalClosure_minimal _ hker φ.isClosed_ker
  apply hne
  ext x
  exact hk (htop ▸ Submodule.mem_top)
