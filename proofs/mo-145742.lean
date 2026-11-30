import OMAStatements.S_mo_145742
import Mathlib

open OMA.S_mo_145742

open MeasureTheory Set Filter
open scoped ENNReal Topology

private noncomputable def width (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹ ^ 2

private def amplitude (n : ℕ) : ℝ := (n : ℝ) + 2

private noncomputable def parameter (n : ℕ) : ℝ := 1 - (amplitude n)⁻¹

private theorem amplitude_pos (n : ℕ) : 0 < amplitude n := by unfold amplitude; positivity

private theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

private theorem width_le_one (n : ℕ) : width n ≤ 1 := by
  have hinv : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n by positivity])
  exact pow_le_one₀ (by positivity) hinv

private theorem parameter_mem (n : ℕ) : parameter n ∈ Ioc (0 : ℝ) 1 := by
  have ha : 0 < (amplitude n)⁻¹ := inv_pos.mpr (amplitude_pos n)
  have hb : (amplitude n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by unfold amplitude; linarith [show (0 : ℝ) ≤ n by positivity])
  exact ⟨sub_pos.mpr hb, sub_le_self _ ha.le⟩

private theorem parameter_injective : Function.Injective parameter := by
  intro n m h
  unfold parameter at h
  have he : (amplitude n)⁻¹ = (amplitude m)⁻¹ := by linarith
  have hnm := inv_injective he
  unfold amplitude at hnm
  exact_mod_cast (show (n : ℝ) = (m : ℝ) by linarith)

private def supportBox (n : ℕ) : Set Phase :=
  Ioc 0 (width n) ×ˢ (Ioc 0 1 ×ˢ (Ioc 0 1 ×ˢ univ))

private theorem support_measurable (n : ℕ) : MeasurableSet (supportBox n) :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod (measurableSet_Ioc.prod MeasurableSet.univ))

private noncomputable def spike (n : ℕ) : Phase → ℝ := (supportBox n).indicator (fun _ => amplitude n)

private noncomputable def family (ε : ℝ) (_ : ℝ) : Phase → ℝ := by
  classical
  exact if h : ∃ n, parameter n = ε then spike (Classical.choose h) else 0

private theorem family_at (n : ℕ) (t : ℝ) : family (parameter n) t = spike n := by
  classical
  unfold family
  have h : ∃ m, parameter m = parameter n := ⟨n, rfl⟩
  rw [dif_pos h, parameter_injective (Classical.choose_spec h)]

private theorem volume_support (ν : Measure Velocity) [IsFiniteMeasure ν] (n : ℕ) :
    phaseMeasure ν (supportBox n) = ENNReal.ofReal (width n) * ν univ := by
  simp [phaseMeasure, supportBox, Real.volume_Ioc]

private theorem sq_spike (n : ℕ) (x : Phase) :
    spike n x ^ 2 = (supportBox n).indicator (fun _ => amplitude n ^ 2) x := by
  by_cases hx : x ∈ supportBox n <;> simp [spike, hx]

private def timedBox (n : ℕ) : Set (ℝ × Phase) := univ ×ˢ supportBox n

private theorem timed_measurable (n : ℕ) : MeasurableSet (timedBox n) :=
  MeasurableSet.univ.prod (support_measurable n)

private theorem local_volume (ν : Measure Velocity) [IsFiniteMeasure ν] (n : ℕ) :
    boxMeasure ν (timedBox n) = ENNReal.ofReal (width n) * ν univ := by
  have hi : Ioc (0 : ℝ) (width n) ⊆ Ioc 0 1 :=
    Ioc_subset_Ioc_right (width_le_one n)
  simp [boxMeasure, timedBox, supportBox, Measure.restrict_apply, Set.inter_eq_left.mpr hi, Real.volume_Ioc, show (2 : ℝ) - 1 = 1 by norm_num]

private theorem transformed_at (n : ℕ) :
    transformed family (parameter n) =
      (timedBox n).indicator (fun _ => 2 * amplitude n + parameter n * amplitude n ^ 2) := by
  funext p
  rw [transformed, family_at]
  by_cases hx : p.2 ∈ supportBox n
  · simp [spike, timedBox, hx]
  · simp [spike, timedBox, hx]

private noncomputable def weakTest {μ : Measure (ℝ × Phase)} (s : Set (ℝ × Phase)) :
    WeakSpace ℝ (Lp ℝ 1 μ) → ℝ :=
  fun f => ∫ x in s, weakToL1 f x ∂μ

private theorem continuous_test {μ : Measure (ℝ × Phase)} (s : Set (ℝ × Phase)) :
    Continuous (@weakTest μ s) := by
  let T : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM.comp
    (LpToLpRestrictCLM (ℝ × Phase) ℝ ℝ μ 1 s)
  have h : ∀ f, T f = weakTest s f := by
    intro f
    rw [ContinuousLinearMap.comp_apply, ← L1.integral_eq,
      L1.integral_eq_integral]
    exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s f)
  have he : (fun f : WeakSpace ℝ (Lp ℝ 1 μ) => T f) = weakTest s := funext h
  rw [← he]
  exact WeakBilin.eval_continuous (topDualPairing ℝ (Lp ℝ 1 μ)).flip T

theorem OMA.solution : type_of% @OMA.S_mo_145742.main := by
  intro ν hfinite hpositive
  let := hfinite
  have hv : ν univ ≠ ∞ := measure_ne_top _ _
  have hmass : 0 < (ν univ).toReal := ENNReal.toReal_pos hpositive.ne' hv
  let φ := family
  refine ⟨φ, (ν univ).toReal + 1, by positivity, fun _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro ε _ t
    classical
    unfold φ family
    split
    next h => exact (locallyIntegrable_const _).indicator (support_measurable (Classical.choose h))
    next => exact locallyIntegrable_const _
  · intro ε hε t ht
    classical
    change MemLp (family ε t) 2 (phaseMeasure ν) ∧ _
    unfold φ family
    split
    next h =>
      let n := Classical.choose h
      have hm : phaseMeasure ν (supportBox n) ≠ ∞ := by
        rw [volume_support]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv
      refine ⟨memLp_indicator_const 2 (support_measurable n) _ (Or.inr hm), ?_⟩
      change (∫ x, spike n x ^ 2 ∂phaseMeasure ν) < _
      simp_rw [sq_spike]
      rw [integral_indicator (support_measurable n), setIntegral_const, Measure.real_def,
        volume_support, ENNReal.toReal_mul, ENNReal.toReal_ofReal (width_pos n).le, smul_eq_mul]
      have he : width n * amplitude n ^ 2 = 1 := by
        unfold width amplitude
        field_simp
      calc
        width n * (ν univ).toReal * amplitude n ^ 2 = (ν univ).toReal := by
          rw [mul_right_comm, he, one_mul]
        _ < _ := by linarith
    next h => simpa using (show 0 < (ν univ).toReal + 1 from by positivity)
  · classical
    have hL (ε : ℝ) : MemLp (transformed φ ε) 1 (boxMeasure ν) := by
      by_cases hh : ∃ n, parameter n = ε
      · obtain ⟨n, rfl⟩ := hh
        rw [show φ = family from rfl, transformed_at]
        exact memLp_indicator_const 1 (timed_measurable n) _
          (Or.inr (by rw [local_volume]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv))
      · rw [show transformed φ ε = 0 by ext p; simp [transformed, φ, family, hh]]
        exact MemLp.zero
    let F : ℝ → WeakSpace ℝ (Lp ℝ 1 (boxMeasure ν)) :=
      fun ε => (hL ε).toLp (transformed φ ε)
    refine ⟨F, fun ε _ => MemLp.coeFn_toLp (hL ε), ?_⟩
    intro hcompact
    have hEq (n : ℕ) :
        (weakToL1 (F (parameter n)) : ℝ × Phase → ℝ) =ᵐ[boxMeasure ν]
          (timedBox n).indicator (fun _ => 2 * amplitude n + parameter n * amplitude n ^ 2) := by
      rw [← transformed_at]
      exact MemLp.coeFn_toLp (hL _)
    let μ := boxMeasure ν
    have htot (n : ℕ) : (ν univ).toReal ≤ weakTest univ (F (parameter n)) := by
      simp only [weakTest, Measure.restrict_univ]
      rw [integral_congr_ae (hEq n), integral_indicator (timed_measurable n), setIntegral_const,
        Measure.real_def, local_volume, ENNReal.toReal_mul, ENNReal.toReal_ofReal (width_pos n).le,
        smul_eq_mul]
      have ha := amplitude_pos n
      have hcalc : width n * (2 * amplitude n + parameter n * amplitude n ^ 2) =
          1 + (amplitude n)⁻¹ := by
        change (amplitude n)⁻¹ ^ 2 * _ = _
        unfold parameter
        field_simp
        ring
      rw [mul_right_comm, hcalc]
      nlinarith [inv_pos.mpr ha]
    have hnested : Antitone timedBox := by
      intro n m hnm
      have hnm' : amplitude n ≤ amplitude m := by
        unfold amplitude
        exact add_le_add_left (Nat.cast_le.mpr hnm) _
      have hw : width m ≤ width n :=
        pow_le_pow_left₀ (inv_nonneg.mpr (amplitude_pos m).le)
          (inv_le_inv₀ (amplitude_pos m) (amplitude_pos n) |>.2 (by simpa using hnm')) 2
      exact Set.prod_mono_right (Set.prod_mono_left (Ioc_subset_Ioc_right hw))
    have hinter : (⋂ n, timedBox n) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hp' (n : ℕ) : p.2.1 ∈ Ioc 0 (width n) :=
        (Set.mem_iInter.mp hp n).2.1
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / p.2.1)
      have hpos := (hp' n).1
      have hn' : (p.2.1)⁻¹ < amplitude n := by
        simpa [one_div, amplitude] using lt_trans hn (show (n : ℝ) < (n : ℝ) + 2 by linarith)
      have hi : (amplitude n)⁻¹ < p.2.1 :=
        by simpa only [inv_inv] using (inv_lt_inv₀ (amplitude_pos n) (inv_pos.mpr hpos)).2 hn'
      have hz : width n ≤ (amplitude n)⁻¹ := by
        change (amplitude n)⁻¹ ^ 2 ≤ _
        have hle : (amplitude n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by unfold amplitude; linarith [show (0 : ℝ) ≤ n by positivity])
        nlinarith [mul_nonneg (inv_pos.mpr (amplitude_pos n)).le (sub_nonneg.mpr hle)]
      exact (not_lt_of_ge (hp' n).2) (lt_of_le_of_lt hz hi)
    let seq := fun n => F (parameter n)
    let closedTail (N : ℕ) := closure (seq '' Ici N)
    have hnonempty (N : ℕ) : (closedTail N).Nonempty :=
      ⟨seq N, subset_closure ⟨N, mem_Ici.mpr le_rfl, rfl⟩⟩
    have hsub (N : ℕ) : closedTail N ⊆ closure (F '' Ioc 0 1) :=
      closure_mono (by rintro _ ⟨n, _, rfl⟩; exact ⟨parameter n, parameter_mem n, rfl⟩)
    have htail : Antitone closedTail := fun n m hnm =>
      closure_mono (Set.image_mono (Ici_subset_Ici.mpr hnm))
    obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      closedTail (fun n => htail (Nat.le_succ n)) hnonempty
      (hcompact.of_isClosed_subset isClosed_closure (hsub 0)) (fun _ => isClosed_closure)
    have hf_total : (ν univ).toReal ≤ weakTest univ f := by
      have hc : IsClosed {g : WeakSpace ℝ (Lp ℝ 1 μ) | (ν univ).toReal ≤ weakTest univ g} :=
        isClosed_le continuous_const (continuous_test univ)
      exact (closure_minimal (by rintro _ ⟨n, _, rfl⟩; exact htot n) hc) (Set.mem_iInter.mp hf 0)
    have hf_out (N : ℕ) : weakTest (timedBox N)ᶜ f = 0 := by
      have hc : IsClosed {g : WeakSpace ℝ (Lp ℝ 1 μ) | weakTest (timedBox N)ᶜ g = 0} :=
        isClosed_eq (continuous_test _) continuous_const
      apply closure_minimal _ hc (Set.mem_iInter.mp hf N)
      rintro _ ⟨n, hn, rfl⟩
      change weakTest (timedBox N)ᶜ (F (parameter n)) = 0
      unfold weakTest
      rw [integral_congr_ae (ae_mono Measure.restrict_le_self (hEq n))]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro p hp
      have hpn : p ∉ timedBox n := fun he => hp (hnested hn he)
      simp [hpn]
    have hconv : Tendsto (fun n => weakTest (timedBox n)ᶜ f) atTop
        (𝓝 (weakTest univ f)) := by
      have hUnion : (⋃ n, (timedBox n)ᶜ) = univ := by rw [← Set.compl_iInter, hinter, Set.compl_empty]
      unfold weakTest
      rw [← hUnion]
      exact tendsto_setIntegral_of_monotone (fun n => (timed_measurable n).compl)
        (fun n m h => Set.compl_subset_compl.mpr (hnested h))
        ((L1.integrable_coeFn (weakToL1 f)).integrableOn)
    simp_rw [hf_out] at hconv
    have hzero : weakTest univ f = 0 := tendsto_nhds_unique hconv tendsto_const_nhds
    linarith
