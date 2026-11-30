import OMAStatements.S_mo_140702
import Mathlib

open OMA.S_mo_140702

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval

private def prefixCell (w : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) :=
  if w n = true then
    (↑(Finset.range (n + 1)) : Set ℕ).pi fun i => {if i = n then false else w i}
  else ∅

private theorem cell_mem_iff {w v : ℕ → Bool} {n : ℕ} :
    v ∈ prefixCell w n ↔ v n = false ∧ w n = true ∧ ∀ j < n, v j = w j := by
  classical
  by_cases hn : w n = true
  · rw [prefixCell, if_pos hn]
    simp only [Set.mem_pi, Set.mem_singleton_iff, hn, true_and]
    constructor
    · intro h
      exact ⟨by simpa using h n (Finset.mem_range.mpr (Nat.lt_succ_self _)), fun j hj => by
        simpa [Nat.ne_of_lt hj] using h j (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))⟩
    · intro h j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) with hlt | rfl
      · simpa [Nat.ne_of_lt hlt] using h.2 j hlt
      · simpa using h.1
  · simp [prefixCell, hn]

private theorem disjointCells (w : ℕ → Bool) : Pairwise (fun i j => Disjoint (prefixCell w i) (prefixCell w j)) := by
  have hd (i j : ℕ) (hij : i < j) : Disjoint (prefixCell w i) (prefixCell w j) := by
    rw [Set.disjoint_left]
    intro v hi hj
    obtain ⟨h₀, h₁, _⟩ := cell_mem_iff.mp hi
    obtain ⟨_, _, hj'⟩ := cell_mem_iff.mp hj
    have he := hj' i hij
    rw [h₀, h₁] at he
    contradiction
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (hd i j) (fun h => (hd j i h).symm)

private theorem measurableCell (w : ℕ → Bool) (n : ℕ) : MeasurableSet (prefixCell w n) := by
  classical
  unfold prefixCell
  split
  · exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_singleton _)
  · exact MeasurableSet.empty

private noncomputable def clipped (p : ℝ) : I := Set.projIcc 0 1 zero_le_one p

private noncomputable def integrand (k m : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((clipped p : ℝ) ^ k * (1 - (clipped p : ℝ)) ^ m)

private theorem integrand_measurable (k m : ℕ) : Measurable (integrand k m) := by
  unfold integrand clipped
  simp only [Set.coe_projIcc]
  fun_prop

private theorem cellMass (w : ℕ → Bool) (n : ℕ) (p : ℝ) :
    biasedDigits p (prefixCell w n) =
      if w n = true then integrand (earlierOnes w n) (n + 1 - earlierOnes w n) p else 0 := by
  classical
  by_cases h : w n = true
  · let q := clipped p
    have hq : 0 ≤ (q : ℝ) := q.2.1
    have hq' : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
    rw [prefixCell, if_pos h, if_pos h, biasedDigits, Measure.infinitePi_pi _]
    swap
    · intro i hi
      exact measurableSet_singleton _
    rw [Finset.prod_range_succ]
    have bern (b : Bool) : bernoulliMeasure true false q {b} =
        if b = true then ENNReal.ofReal q else ENNReal.ofReal (1 - (q : ℝ)) := by
      cases b <;>
        simp [bernoulliMeasure_apply q (measurableSet_singleton _), unitInterval.toNNReal,
          ENNReal.ofReal_eq_coe_nnreal hq, ENNReal.ofReal_eq_coe_nnreal hq'] <;> rfl
    have hprod :
        (∏ i ∈ Finset.range n, bernoulliMeasure true false q {if i = n then false else w i}) =
          (ENNReal.ofReal q) ^ earlierOnes w n *
            ENNReal.ofReal (1 - (q : ℝ)) ^ (n - earlierOnes w n) := by
      calc
        _ = ∏ i ∈ Finset.range n, if w i = true then ENNReal.ofReal q else
            ENNReal.ofReal (1 - (q : ℝ)) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi)), bern]
        _ = _ := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
          have hcounts := (Finset.range n).card_filter_add_card_filter_not (fun i => w i = true)
          rw [Finset.card_range] at hcounts
          have he : ((Finset.range n).filter fun i => ¬ w i = true).card =
              n - earlierOnes w n := by unfold earlierOnes; omega
          rw [he, earlierOnes]
    have hk : earlierOnes w n ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    rw [if_pos (rfl : n = n)]
    change ((∏ i ∈ Finset.range n, bernoulliMeasure true false q {if i = n then false else w i}) *
      bernoulliMeasure true false q {false}) = _
    rw [hprod, bern false, if_neg Bool.false_ne_true, mul_assoc, ← pow_succ]
    have hn : n - earlierOnes w n + 1 = n + 1 - earlierOnes w n := by omega
    rw [hn, integrand, ENNReal.ofReal_mul (pow_nonneg hq _),
      ENNReal.ofReal_pow hq, ENNReal.ofReal_pow hq']
  · simp [prefixCell, h]

private theorem betaWeight (k m : ℕ) :
    (∫ p : ℝ in 0..1, p ^ k * (1 - p) ^ m) =
      (↑((k + m + 1) * (k + m).choose k) : ℝ)⁻¹ := by
  have hβ := Complex.betaIntegral_eval_nat_add_one_right
    (u := (k : ℂ) + 1) (by simp; positivity) m
  have hint : Complex.betaIntegral (k + 1 : ℂ) (m + 1 : ℂ) =
      Complex.ofReal (∫ p : ℝ in 0..1, p ^ k * (1 - p) ^ m) := by
    calc
      _ = ∫ p : ℝ in 0..1, ((p ^ k * (1 - p) ^ m : ℝ) : ℂ) := by
        simp only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast,
          Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
      _ = _ := intervalIntegral.integral_ofReal
  rw [hint] at hβ
  have hprod : (∏ j ∈ Finset.range (m + 1), ((k : ℂ) + 1 + j)) =
      ((k + 1).ascFactorial (m + 1) : ℕ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    simp
  rw [hprod] at hβ
  have hf : (k + 1).ascFactorial (m + 1) = ((k + m + 1) * (k + m).choose k) * m.factorial := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
    rw [Nat.factorial_mul_ascFactorial, ← Nat.add_assoc, Nat.factorial_succ]
    calc
      _ = (k + m + 1) * ((k + m).choose k * k.factorial * m.factorial) := by
        have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
        simpa only [Nat.add_sub_cancel_left] using congrArg
          (fun d : ℕ => (k + m + 1) * d) hchoose.symm
      _ = _ := by ring
  rw [hf] at hβ
  apply Complex.ofReal_injective
  rw [hβ]
  push_cast
  have hm : (↑m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hc : (↑((k + m).choose k) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right k m))
  have hsum : ((k : ℂ) + m + 1) ≠ 0 := by
    exact_mod_cast (by omega : k + m + 1 ≠ 0)
  field_simp

private theorem lintegralWeight (k m : ℕ) :
    (∫⁻ p in Ioc (0 : ℝ) 1, integrand k m p) =
      ((↑((k + m + 1) * (k + m).choose k) : ℝ≥0∞))⁻¹ := by
  have he (p : ℝ) (hp : p ∈ Ioc (0 : ℝ) 1) :
      integrand k m p = ENNReal.ofReal (p ^ k * (1 - p) ^ m) := by
    unfold integrand clipped
    rw [Set.projIcc_of_mem zero_le_one (show p ∈ Icc (0 : ℝ) 1 from ⟨hp.1.le, hp.2⟩)]
  rw [lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall he))]
  have hInt : IntervalIntegrable (fun p : ℝ => p ^ k * (1 - p) ^ m) volume 0 1 :=
    (by fun_prop : Continuous (fun p : ℝ => p ^ k * (1 - p) ^ m)).intervalIntegrable _ _
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (fun p : ℝ => p ^ k * (1 - p) ^ m) :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun p hp =>
      mul_nonneg (pow_nonneg hp.1.le _) (pow_nonneg (sub_nonneg.mpr hp.2) _))
  rw [← ofReal_integral_eq_lintegral_ofReal hInt.1 hNonneg,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), betaWeight]
  have hchoose := Nat.choose_pos (Nat.le_add_right k m)
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.mul_pos (by omega) hchoose)]
  norm_cast

theorem OMA.solution : type_of% @OMA.S_mo_140702.main := by
  intro w
  classical
  have hUnion : lexBelow w = ⋃ n, prefixCell w n := by
    ext v
    exact ⟨fun ⟨n, hn⟩ => mem_iUnion.mpr ⟨n, cell_mem_iff.mpr hn⟩,
      fun hv => by obtain ⟨n, hn⟩ := mem_iUnion.mp hv; exact ⟨n, cell_mem_iff.mp hn⟩⟩
  have hMass (p : ℝ) : biasedDigits p (lexBelow w) =
      ∑' n, if w n = true then integrand (earlierOnes w n) (n + 1 - earlierOnes w n) p else 0 := by
    rw [hUnion, measure_iUnion (disjointCells w) (measurableCell w)]
    simp_rw [cellMass]
  simp_rw [hMass]
  rw [lintegral_tsum]
  · congr 1
    funext n
    by_cases h : w n = true
    · simp only [if_pos h]
      rw [lintegralWeight]
      have hk : earlierOnes w n ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      have hsum : earlierOnes w n + (n + 1 - earlierOnes w n) = n + 1 := by omega
      rw [hsum, Nat.cast_mul]
    · simp [h]
  · intro n
    by_cases h : w n = true
    · simpa only [if_pos h] using
        (integrand_measurable (earlierOnes w n) (n + 1 - earlierOnes w n)).aemeasurable
    · simp [h]
