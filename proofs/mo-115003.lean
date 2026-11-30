import OMAStatements.S_mo_115003

open MeasureTheory ProbabilityTheory OMA.S_mo_115003
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_115003.main := by
  intro X _ base p q π ν _ _ K _ r _ hr hp hq hπ hstat haccept
  let a : ℝ≥0∞ := r
  let b : ℝ≥0∞ := 1 - a
  have ha : a < 1 := by change (r : ℝ≥0∞) < 1; exact_mod_cast hr
  have : IsFiniteMeasure (a • π) := by
    refine ⟨?_⟩
    simp [Measure.smul_apply, ha.trans ENNReal.one_lt_top]
  have hb : b ≠ 0 := (tsub_pos_of_lt ha).ne'
  have hbfin : b ≠ ∞ := (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have sumab : a + b = 1 := add_tsub_cancel_of_le ha.le
  have minor (x : X) : a • π ≤ K x := by
    apply le_trans _ (haccept x)
    rw [hπ, ← withDensity_smul' a _ (ha.trans ENNReal.one_lt_top).ne]
    apply withDensity_mono
    filter_upwards [] with y
    change (r : ℝ≥0∞) * ↑(p y) ≤ ↑(min (q y) (p y * q x / p x))
    exact_mod_cast le_min (hq y) ((le_div_iff₀ (hp x)).2 (by
      calc
        r * p y * p x = p y * (r * p x) := by ring
        _ ≤ p y * q x := by gcongr; exact hq x))
  have splitLaw (η : Measure X) [IsProbabilityMeasure η] :
      ∃ ζ : Measure X, IsProbabilityMeasure ζ ∧ K ∘ₘ η = a • π + b • ζ := by
    have hle : a • π ≤ K ∘ₘ η := by
      apply Measure.le_iff.2
      intro s hs
      rw [Measure.bind_apply hs K.aemeasurable]
      calc
        (a • π) s = ∫⁻ _ : X, (a • π) s ∂η := by simp
        _ ≤ _ := lintegral_mono (fun x => minor x s)
    let ζ := b⁻¹ • ((K ∘ₘ η) - a • π)
    have hval : ((K ∘ₘ η) - a • π) Set.univ = b := by
      rw [Measure.sub_apply MeasurableSet.univ hle, measure_univ, Measure.smul_apply,
        measure_univ, smul_eq_mul, mul_one]
    have hcancel : b * b⁻¹ = 1 := ENNReal.mul_inv_cancel hb hbfin
    refine ⟨ζ, ⟨?_⟩, ?_⟩
    · change b⁻¹ * ((K ∘ₘ η) - a • π) Set.univ = 1
      rw [hval, mul_comm, hcancel]
    · dsimp [ζ]
      rw [smul_smul, hcancel, one_smul, add_comm, Measure.sub_add_cancel_of_le hle]
  let step : Measure X → Measure X := fun μ => K ∘ₘ μ
  have mixture (n : ℕ) : ∃ (c : ℝ≥0∞) (η : Measure X),
      IsProbabilityMeasure η ∧ c + b ^ n = 1 ∧ step^[n] ν = c • π + b ^ n • η := by
    induction n with
    | zero => exact ⟨0, ν, inferInstance, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨c, η, hprob, hsum, heq⟩ := ih
      let : IsProbabilityMeasure η := hprob
      obtain ⟨ζ, hζ, hs⟩ := splitLaw η
      refine ⟨c + b ^ n * a, ζ, hζ, ?_, ?_⟩
      · rw [pow_succ, add_assoc, ← mul_add, sumab, mul_one, hsum]
      · rw [Function.iterate_succ_apply', heq]
        change K ∘ₘ (c • π + b ^ n • η) = _
        rw [Measure.comp_add, Measure.comp_smul, hstat, Measure.comp_smul, hs,
          smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, pow_succ]
  intro n s hs
  change (step^[n] ν) s ≤ π s + b ^ n ∧ π s ≤ (step^[n] ν) s + b ^ n
  obtain ⟨c, η, hη, hsum, heq⟩ := mixture n
  let : IsProbabilityMeasure η := hη
  have hc : c ≤ 1 := by rw [← hsum]; exact le_self_add
  have hπs : π s ≤ 1 := by simpa using measure_mono (μ := π) (Set.subset_univ s)
  have hηs : η s ≤ 1 := by simpa using measure_mono (μ := η) (Set.subset_univ s)
  rw [heq, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  change c * π s + b ^ n * η s ≤ π s + b ^ n ∧
    π s ≤ c * π s + b ^ n * η s + b ^ n
  constructor
  · have h1 : c * π s ≤ 1 * π s := by gcongr
    have h2 : b ^ n * η s ≤ b ^ n * 1 := by gcongr
    simpa using add_le_add h1 h2
  · calc
      π s = (c + b ^ n) * π s := by rw [hsum, one_mul]
      _ = c * π s + b ^ n * π s := add_mul ..
      _ ≤ c * π s + b ^ n * η s + b ^ n :=
        by
          have h : b ^ n * π s ≤ b ^ n * 1 := by gcongr
          exact add_le_add le_self_add (by simpa using h)
