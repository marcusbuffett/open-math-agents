import OMAStatements.S_mo_258235

open OMA.S_mo_258235 MeasureTheory ProbabilityTheory Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_258235.main := by
  intro a₁ b₁ a₂ b₂ n ha₁ hb₁ ha₂ hb₂ hn f L R
  have qfacts (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      MapsTo (quantile a b) (Icc 0 1) (Icc 0 1) ∧ MonotoneOn (quantile a b) (Icc 0 1) := by
    let := isProbabilityMeasureBeta ha hb
    have hcdf : cdf (betaMeasure a b) 1 = 1 := by
      have hzero : betaMeasure a b (Ioi 1) = 0 := by
        rw [betaMeasure, withDensity_apply _ measurableSet_Ioi]
        exact setLIntegral_eq_zero measurableSet_Ioi
          (fun x hx => betaPDF_eq_zero_of_one_le (le_of_lt hx))
      have hone : betaMeasure a b (Iic 1) = 1 := by
        have he := measure_add_measure_compl (μ := betaMeasure a b) (measurableSet_Iic (a := (1 : ℝ)))
        rw [compl_Iic, hzero, add_zero, measure_univ] at he
        exact he
      rw [cdf_eq_real, measureReal_def, hone, ENNReal.toReal_one]
    let S := fun t : ℝ => {x : ℝ | x ∈ Icc 0 1 ∧ t ≤ cdf (betaMeasure a b) x}
    have hl (t : ℝ) : 0 ∈ lowerBounds (S t) := fun _ hx => hx.1.1
    have hr (t : ℝ) (ht : t ≤ 1) : 1 ∈ S t := ⟨⟨zero_le_one, le_rfl⟩, by rw [hcdf]; exact ht⟩
    constructor
    · intro t ht
      exact ⟨le_csInf ⟨1, hr t ht.2⟩ (hl t), csInf_le ⟨0, hl t⟩ (hr t ht.2)⟩
    · intro t ht s hs hts
      apply csInf_le_csInf ⟨0, hl t⟩ ⟨1, hr s hs.2⟩
      intro x hx
      exact ⟨hx.1, hts.trans hx.2⟩
  obtain ⟨h₁, hm₁⟩ := qfacts a₁ b₁ ha₁ hb₁
  obtain ⟨h₂, hm₂⟩ := qfacts a₂ b₂ ha₂ hb₂
  have hf : MapsTo f (Icc 0 1) (Icc 0 1) := by
    intro t ht
    exact ⟨mul_nonneg (h₁ ht).1 (h₂ ht).1,
      mul_le_one₀ (h₁ ht).2 (h₂ ht).1 (h₂ ht).2⟩
  have hm : MonotoneOn f (Icc 0 1) := by
    intro t ht s hs hts
    exact mul_le_mul (hm₁ ht hs hts) (hm₂ ht hs hts) (h₂ ht).1 (h₁ hs).1
  let x := fun i : ℕ => (i : ℝ) / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx₀ : x 0 = 0 := by simp [x]
  have hxₙ : x n = 1 := div_self hn'.ne'
  have hx (i : ℕ) (hi : i ≤ n) : x i ∈ Icc 0 1 :=
    ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast hi)⟩
  have hstep (i : ℕ) : x i ≤ x (i + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hn'.le
  have hi (i : ℕ) (hnn : i < n) : IntervalIntegrable f volume (x i) (x (i + 1)) := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le (hstep i)]
    exact hm.mono (Icc_subset_Icc (hx i hnn.le).1 (hx (i + 1) hnn).2)
  have hsum : (∑ i ∈ Finset.range n, ∫ t in x i..x (i + 1), f t) =
      ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hi, hx₀, hxₙ]
  have hlen (i : ℕ) : x (i + 1) - x i = 1 / n := by simp [x, Nat.cast_add, add_div]
  have hbounds (i : ℕ) (hin : i ∈ Finset.range n) :
      f (x i) / n ≤ (∫ t in x i..x (i + 1), f t) ∧
        (∫ t in x i..x (i + 1), f t) ≤ f (x (i + 1)) / n := by
    have hin' := Finset.mem_range.mp hin
    have hs := Icc_subset_Icc (hx i hin'.le).1 (hx (i + 1) hin').2
    have hleft := intervalIntegral.integral_mono_on (hstep i)
      (intervalIntegrable_const (c := f (x i))) (hi i hin')
      (fun t ht => hm (hx i hin'.le) (hs ht) ht.1)
    have hright := intervalIntegral.integral_mono_on (hstep i)
      (hi i hin') (intervalIntegrable_const (c := f (x (i + 1))))
      (fun t ht => hm (hs ht) (hx (i + 1) hin') ht.2)
    simpa only [intervalIntegral.integral_const, hlen, smul_eq_mul, one_div_mul_eq_div] using
      And.intro hleft hright
  have hL : L = ∑ i ∈ Finset.range n, f (x i) / n := by simp only [L, x, Finset.sum_div]
  have hR : R = ∑ i ∈ Finset.range n, f (x (i + 1)) / n := by
    simp only [R, x, Finset.sum_div, Nat.cast_add, Nat.cast_one]
  constructor
  · rw [hL, ← hsum]
    exact Finset.sum_le_sum fun i hi => (hbounds i hi).1
  constructor
  · rw [hR, ← hsum]
    exact Finset.sum_le_sum fun i hi => (hbounds i hi).2
  · have htel := Finset.sum_range_sub (fun i => f (x i) / n) n
    rw [hR, hL, ← Finset.sum_sub_distrib, htel, hx₀, hxₙ, ← sub_div]
    apply div_le_div_of_nonneg_right _ hn'.le
    linarith [(hf (show 0 ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)).1,
      (hf (show 1 ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)).2]
