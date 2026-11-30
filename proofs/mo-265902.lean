import OMAStatements.S_mo_265902
import Mathlib

open OMA.S_mo_265902

open InnerProductSpace Filter Finset Topology

private theorem compare_norm {x y : H} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : ‖x‖ ≤ ‖y‖ :=
  lp.norm_mono (by norm_num) h

private theorem multiplier_contract {A : Operator} {a : ℕ → ℂ}
    (hA : IsMultiplier A a) (ha : ∀ n, ‖a n‖ ≤ 1) (x : H) : ‖A x‖ ≤ ‖x‖ := by
  apply compare_norm
  intro i
  rw [hA, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha i)

private theorem adjoint_multiplier {A : Operator} {a : ℕ → ℂ} (hA : IsMultiplier A a) :
    IsMultiplier A.adjoint (fun i => star (a i)) := by
  intro x i
  have h := ContinuousLinearMap.adjoint_inner_right A (lp.single 2 i (1 : ℂ)) x
  rw [lp.inner_single_left] at h
  have hae : A (lp.single 2 i (1 : ℂ)) = lp.single 2 i (a i) := by
    ext j
    change (A (lp.single 2 i (1 : ℂ))) j = (lp.single (E := fun _ : ℕ => ℂ) 2 i (a i)) j
    rw [hA]
    by_cases hij : j = i <;> simp [lp.single_apply, hij, Pi.single, Function.update]
  rw [hae, lp.inner_single_left] at h
  simpa [mul_comm] using h

private theorem one_vector (x : H) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (A : Operator) (a : ℕ → ℂ), IsMultiplier A a →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n < N, ‖a n‖ ≤ δ) → ‖A x‖ < η := by
  have hs := (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x).tendsto_sum_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hs (η / 2) (by positivity))
  let y : H := ∑ i ∈ range N, lp.single 2 i (x i)
  have hxy : ‖x - y‖ < η / 2 := by
    simpa [y, dist_eq_norm, norm_sub_rev] using hN N le_rfl
  refine ⟨N, η / (2 * (‖x‖ + 1)), by positivity, ?_⟩
  intro A a hA ha hsmall
  set δ := η / (2 * (‖x‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hy : ‖A y‖ ≤ δ * ‖x‖ := by
    have h := compare_norm (x := A y) (y := (δ : ℂ) • x) fun i => by
      rw [hA]
      change ‖a i * y i‖ ≤ ‖(δ : ℂ) * x i‖
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have hyi : y i = if i < N then x i else 0 := by
        calc
          y i = ∑ j ∈ range N, (lp.single (E := fun _ : ℕ => ℂ) 2 j (x j)) i := by
            exact map_sum (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i) _ _
          _ = if i < N then x i else 0 := by
            by_cases hi : i ∈ range N
            · rw [if_pos (mem_range.mp hi), Finset.sum_eq_single_of_mem i hi]
              · simp [lp.single_apply, Pi.single, Function.update]
              · intro j _ hj
                simp [lp.single_apply, Ne.symm hj, Pi.single, Function.update]
            · rw [if_neg (fun h => hi (mem_range.mpr h))]
              apply Finset.sum_eq_zero
              intro j hj
              have hij : i ≠ j := fun e => hi (e ▸ hj)
              simp [lp.single_apply, hij, Pi.single, Function.update]
      rw [hyi]
      split_ifs with hi
      · exact mul_le_mul_of_nonneg_right (hsmall i hi) (norm_nonneg _)
      · simpa using mul_nonneg hδ.le (norm_nonneg (x i))
    rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h
  have hdx : δ * ‖x‖ < η / 2 := by
    have he : δ * (‖x‖ + 1) = η / 2 := by
      dsimp [δ]
      field_simp
    linarith
  rw [← sub_add_cancel x y, map_add]
  exact (norm_add_le _ _).trans_lt (by
    linarith [multiplier_contract hA ha (x - y)])

private theorem small_series (u v : ℕ → H)
    (hs : Summable (fun j => ‖u j‖ * ‖v j‖)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (A : Operator) (a : ℕ → ℂ), IsMultiplier A a →
        (∀ n, ‖a n‖ ≤ 1) → (∀ n < N, ‖a n‖ ≤ δ) →
        Summable (fun j => ‖A (u j)‖ * ‖v j‖) ∧ ∑' j, ‖A (u j)‖ * ‖v j‖ < ε := by
  obtain ⟨K₀, hK⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 hs.tendsto_sum_tsum_nat (ε / 2) (by positivity))
  let K := K₀ + 1
  have hKpos : 0 < K := by dsimp [K]; omega
  have htail : (∑' j, ‖u (j + K)‖ * ‖v (j + K)‖) < ε / 2 := by
    have he := hs.sum_add_tsum_nat_add K
    have hd := hK K (by dsimp [K]; omega)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  let η := ε / (2 * ((∑ j ∈ range K, ‖v j‖) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  classical
  choose M d hd hMd using fun j => one_vector (u j) η hη
  let N := (range K).sup M
  have hne : (range K).Nonempty := ⟨0, mem_range.mpr hKpos⟩
  let δ := (range K).inf' hne d
  refine ⟨N, δ, (lt_inf'_iff hne).2 (fun j _ => hd j), ?_⟩
  intro A a hA ha hsmall
  have hdom (j : ℕ) : ‖A (u j)‖ * ‖v j‖ ≤ ‖u j‖ * ‖v j‖ :=
    mul_le_mul_of_nonneg_right (multiplier_contract hA ha _) (norm_nonneg _)
  have hf : Summable (fun j => ‖A (u j)‖ * ‖v j‖) :=
    hs.of_nonneg_of_le (fun _ => by positivity) hdom
  refine ⟨hf, ?_⟩
  have hfront : ∑ j ∈ range K, ‖A (u j)‖ * ‖v j‖ ≤ η * ∑ j ∈ range K, ‖v j‖ := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (hMd j A a hA ha (fun i hi => ?_)).le
    exact (hsmall i (hi.trans_le (le_sup hj))).trans (inf'_le d hj)
  have hηsum : η * (∑ j ∈ range K, ‖v j‖) < ε / 2 := by
    have he : η * ((∑ j ∈ range K, ‖v j‖) + 1) = ε / 2 := by
      dsimp [η]
      field_simp
    linarith
  have hrest : ∑' j, ‖A (u (j + K))‖ * ‖v (j + K)‖ ≤
      ∑' j, ‖u (j + K)‖ * ‖v (j + K)‖ :=
    (summable_nat_add_iff K).2 hf |>.tsum_le_tsum (fun j => hdom (j + K))
      ((summable_nat_add_iff K).2 hs)
  rw [← hf.sum_add_tsum_nat_add K]
  linarith

private theorem traceNorm_le_cost {T : Operator} (s : NuclearSeries T) : traceNorm T ≤ s.cost := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨t, rfl⟩; exact tsum_nonneg (fun _ => by positivity)⟩
  · exact ⟨s, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_265902.main := by
  intro T hT ε hε
  obtain ⟨s⟩ := hT
  obtain ⟨N₁, δ₁, hδ₁, h₁⟩ := small_series s.left s.right s.summable_cost ε hε
  have hs' : Summable (fun j => ‖s.right j‖ * ‖s.left j‖) := by
    simpa only [mul_comm] using s.summable_cost
  obtain ⟨N₂, δ₂, hδ₂, h₂⟩ := small_series s.right s.left hs' ε hε
  refine ⟨max N₁ N₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro A a hA ha hsmall
  obtain ⟨hf, hf'⟩ := h₁ A a hA ha
    (fun i hi => (hsmall i (hi.trans_le (le_max_left _ _))).trans (min_le_left _ _))
  obtain ⟨hg, hg'⟩ := h₂ A.adjoint (fun i => star (a i)) (adjoint_multiplier hA)
    (fun i => by simpa using ha i)
    (fun i hi => by simpa using
      (hsmall i (hi.trans_le (le_max_right _ _))).trans (min_le_right _ _))
  let f : NuclearSeries (A ∘L T) :=
    ⟨fun j => A (s.left j), s.right, hf, by
      have hm := s.sum_eq.map (ContinuousLinearMap.compL ℂ H H H A)
        (ContinuousLinearMap.continuous _)
      simp only [Function.comp_def, ContinuousLinearMap.compL_apply] at hm
      convert hm using 1
      funext j
      ext x
      simp [InnerProductSpace.rankOne_apply]⟩
  let g : NuclearSeries (T ∘L A) :=
    ⟨s.left, fun j => A.adjoint (s.right j), by simpa only [mul_comm] using hg, by
      have hm := s.sum_eq.map ((ContinuousLinearMap.compL ℂ H H H).flip A)
        (ContinuousLinearMap.continuous _)
      simpa [Function.comp_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        InnerProductSpace.rankOne_comp] using hm⟩
  refine ⟨⟨f⟩, ⟨g⟩, (traceNorm_le_cost f).trans_lt hf', (traceNorm_le_cost g).trans_lt ?_⟩
  simpa only [NuclearSeries.cost, g, mul_comm] using hg'
