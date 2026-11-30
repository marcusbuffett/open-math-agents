import OMAStatements.S_mo_303932
import Mathlib

open OMA.S_mo_303932

open MeasureTheory Filter Set
open scoped Topology

private noncomputable def pulse (t p : ℝ) : ℝ := p * Real.smoothTransition (1 - ((1 + t) * p)^2)

private noncomputable def field (a : ℝ × ℝ) : ℝ × ℝ :=
  ((1 + a.1) * pulse a.1 a.2, pulse a.1 a.2)

private noncomputable def trajectory (p q t : ℝ) : State := (field (t, p), field (t, q))

private theorem continuousField : Continuous field := by
  unfold field pulse
  fun_prop

private theorem smoothField (t : ℝ) : ContDiff ℝ 1 (fun p => field (t, p)) := by
  unfold field pulse
  fun_prop

private theorem fieldZero (p : ℝ) : ∃ T : ℝ, 0 ≤ T ∧ ∀ t, T ≤ t → field (t, p) = 0 := by
  by_cases hp : p = 0
  · exact ⟨0, le_rfl, fun t _ => by simp [field, pulse, hp]⟩
  refine ⟨|p|⁻¹, by positivity, fun t ht => ?_⟩
  have h₀ : 0 < |p| := abs_pos.mpr hp
  have h₁ : 1 ≤ (1 + t) * |p| := by
    have := (div_le_iff₀ h₀).mp (show 1 / |p| ≤ 1 + t by rw [one_div]; linarith)
    exact this
  have h₂ : 1 ≤ ((1 + t) * p)^2 := by
    rw [mul_pow, ← sq_abs p, ← mul_pow]
    nlinarith
  simp [field, pulse, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h₂)]

private theorem pulseZeroForward {t p : ℝ} (ht : 0 ≤ t) {u : ℝ} (hu : 0 ≤ u)
    (hz : pulse t p = 0) : pulse (t + u) p = 0 := by
  rcases mul_eq_zero.mp hz with hp | hb
  · simp [pulse, hp]
  have hr := Real.smoothTransition.zero_iff_nonpos.mp hb
  have hp : ((1 + t) * p)^2 ≤ ((1 + (t + u)) * p)^2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg p)
  exact mul_eq_zero.mpr (Or.inr (Real.smoothTransition.zero_of_nonpos (by linarith)))

private theorem timeAverage {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∃ M, ∀ x, ‖f x‖ ≤ M) {T c : ℝ} (hc : ∀ t ≥ T, f t = c) :
    Tendsto (fun t : ℝ => t⁻¹ * (∫ s in (0 : ℝ)..t, f s)) atTop (𝓝 c) := by
  obtain ⟨M, hM⟩ := hb
  have hInt (a b : ℝ) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top) hf.aestronglyMeasurable
      (Eventually.of_forall hM)
  have hlim := (tendsto_inv_atTop_zero.mul
    (tendsto_const_nhds (x := (∫ s in (0 : ℝ)..T, f s) - T * c))).add
      (tendsto_const_nhds (x := c))
  simp only [zero_mul, zero_add] at hlim
  refine hlim.congr' (eventually_atTop.2 ⟨max T 1, fun t ht => ?_⟩)
  have hle : T ≤ t := (le_max_left _ _).trans ht
  have ht0 : t ≠ 0 := by have := (le_max_right T (1 : ℝ)).trans ht; linarith
  simp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (hInt 0 T) (hInt T t)]
  have htail : (∫ s in T..t, f s) = (t - T) * c := by
    calc
      _ = ∫ _ in T..t, c := intervalIntegral.integral_congr (fun x hx =>
        hc x (by rw [uIcc_of_le hle] at hx; exact hx.1))
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [htail]
  field_simp
  <;> ring

-- A nonzero pulse encodes its current time as the ratio of its two coordinates.
private noncomputable def elapsed (z : State) : ℝ :=
  if z.1.2 ≠ 0 then max 0 (z.1.1 / z.1.2 - 1) else max 0 (z.2.1 / z.2.2 - 1)

private noncomputable def advance (p q t : ℝ) (z : State) : State :=
  if t = 0 then z else if z.1.2 = 0 ∧ z.2.2 = 0 then 0
    else trajectory p q (elapsed z + t)

private theorem measAdvance (p q t : ℝ) : Measurable (advance p q t) := by
  unfold advance elapsed
  have htraj : Measurable (trajectory p q) := by
    unfold trajectory
    exact ((continuousField.comp (by fun_prop)).prodMk
      (continuousField.comp (by fun_prop))).measurable
  have htime : Measurable (fun z : State =>
      if z.1.2 ≠ 0 then max 0 (z.1.1 / z.1.2 - 1) else max 0 (z.2.1 / z.2.2 - 1)) :=
    Measurable.ite (measurableSet_eq_fun (show Measurable (fun z : State => z.1.2) by fun_prop) measurable_const).compl
      (by fun_prop) (by fun_prop)
  split_ifs with ht
  · exact measurable_id
  exact Measurable.ite
    ((measurableSet_eq_fun (by fun_prop) measurable_const).inter
      (measurableSet_eq_fun (by fun_prop) measurable_const)) measurable_const
    (htraj.comp (htime.add_const t))

private theorem advanceOrbit {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (p q : ℝ) :
    advance p q u (trajectory p q t) = trajectory p q (t + u) := by
  by_cases hu₀ : u = 0
  · simp [advance, hu₀]
  by_cases hp : pulse t p = 0
  · by_cases hq : pulse t q = 0
    · have hp' := pulseZeroForward ht hu hp
      have hq' := pulseZeroForward ht hu hq
      simp [advance, hu₀, trajectory, field, hp, hq, hp', hq']; rfl
    · simp [advance, hu₀, elapsed, trajectory, field, hp, hq, ht]
  · simp [advance, hu₀, elapsed, trajectory, field, hp, ht]

private theorem elapsedNonneg (z : State) : 0 ≤ elapsed z := by
  unfold elapsed
  split <;> exact le_max_left _ _

private noncomputable def evolution (p q : ℝ) : Evolution (trajectory p q) where
  step := advance p q
  measurableStep := measAdvance p q
  initial := by simp [advance]
  composition := by
    intro t u ht hu z
    by_cases ht₀ : t = 0
    · simp [ht₀, advance]
    by_cases hu₀ : u = 0
    · simp [hu₀, advance]
    have htu : t + u ≠ 0 := by
      exact ne_of_gt (add_pos_of_pos_of_nonneg (lt_of_le_of_ne ht (Ne.symm ht₀)) hu)
    by_cases hz : z.1.2 = 0 ∧ z.2.2 = 0
    · simp [advance, ht₀, hu₀, htu, hz]
    have hinner : advance p q u z = trajectory p q (elapsed z + u) := by
      simp [advance, hu₀, hz]
    rw [hinner, advanceOrbit (add_nonneg (elapsedNonneg _) hu) ht]
    simp only [advance, if_neg htu, if_neg hz]
    congr 1
    ring
  orbit := by
    intro t ht
    simpa using advanceOrbit (t := 0) le_rfl ht p q

private theorem derivField (t : ℝ) : deriv (fun p => field (t, p)) 0 = (1 + t, 1) := by
  have hb : DifferentiableAt ℝ (fun p : ℝ => Real.smoothTransition (1 - ((1 + t) * p)^2)) 0 := by
    fun_prop
  have hP : HasDerivAt (pulse t) 1 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).mul hb.hasDerivAt
    change HasDerivAt (pulse t) _ _ at h
    simpa [Real.smoothTransition.one] using h
  exact ((by simpa using hP.const_mul (1 + t) :
    HasDerivAt (fun p => (1 + t) * pulse t p) (1 + t) 0).prodMk hP).deriv

theorem OMA.solution : type_of% @OMA.S_mo_303932.main := by
  refine ⟨field, continuousField, smoothField, ?_, 0, ?_⟩
  · intro p q
    obtain ⟨Tp, hTp, hp⟩ := fieldZero p
    obtain ⟨Tq, hTq, hq⟩ := fieldZero q
    let T := max Tp Tq + 1
    have hT : 0 < T := by
      have := hTp.trans (le_max_left Tp Tq)
      dsimp [T]
      linarith
    have htraj : ∀ t ≥ T, trajectory p q t = 0 := by
      intro t ht
      have hm : max Tp Tq ≤ t := by dsimp [T] at ht; linarith
      simp [trajectory, hp t ((le_max_left _ _).trans hm), hq t ((le_max_right _ _).trans hm)]
    refine ⟨evolution p q, Measure.dirac 0, ⟨inferInstance, ?_⟩, ?_, ?_⟩
    · intro t _
      rw [Measure.map_dirac' ((evolution p q).measurableStep t)]
      change Measure.dirac (advance p q t 0) = _
      by_cases ht : t = 0 <;> simp [advance, ht]
    · intro μ ⟨hprob, hinv⟩
      have hconst : (evolution p q).step T = fun _ => 0 := by
        funext z
        change advance p q T z = 0
        rw [advance, if_neg hT.ne']
        split
        · rfl
        · exact htraj _ (le_add_of_nonneg_left (elapsedNonneg z))
      rw [← hinv T hT.le, hconst, Measure.map_const, measure_univ, one_smul]
    · intro F hF hB
      rw [integral_dirac]
      have hm : Measurable (trajectory p q) := by
        unfold trajectory
        exact ((continuousField.comp (by fun_prop)).prodMk
          (continuousField.comp (by fun_prop))).measurable
      obtain ⟨M, hM⟩ := hB
      exact timeAverage (hF.comp hm) ⟨M, fun t => hM _⟩
        (fun t ht => congrArg F (htraj t ht))
  · rintro ⟨μ, hμ, law⟩
    let A (n : ℕ) : Set State := {z | z.2.1 ≤ n}
    have hm (n : ℕ) : MeasurableSet (A n) := measurableSet_le (by fun_prop) measurable_const
    have hnull (n : ℕ) : μ (A n) = 0 := by
      let F : State → ℝ := (A n).indicator (fun _ => 1)
      have hF : Measurable F := measurable_const.indicator (hm n)
      have hb : ∀ z, ‖F z‖ ≤ 1 := by
        intro z
        by_cases hz : z ∈ A n <;> simp [F, hz]
      have hformula (t : ℝ) : (field (t, 0), deriv (fun q => field (t, q)) 0) =
          ((0, 0), (1 + t, 1)) := by rw [derivField]; simp [field, pulse]
      have heq : (fun t => F (field (t, 0), deriv (fun q => field (t, q)) 0)) =
          fun t => F ((0, 0), (1 + t, 1)) := by funext t; rw [hformula]
      have hz := law F hF ⟨1, hb⟩
      change Tendsto (fun t : ℝ => t⁻¹ * (∫ s in (0 : ℝ)..t,
        F (field (s, 0), deriv (fun q => field (s, q)) 0))) atTop _ at hz
      rw [heq] at hz
      have hzero := timeAverage (hF.comp (show Measurable (fun t : ℝ =>
        (((0, 0), (1 + t, 1)) : State)) by fun_prop))
        ⟨1, fun _ => hb _⟩ (T := n)
        (c := 0) (fun t ht => by
          change F ((0, 0), (1 + t, 1)) = 0
          apply indicator_of_notMem
          change ¬ 1 + t ≤ (n : ℝ)
          linarith)
      have hi := tendsto_nhds_unique hz hzero
      rw [show F = (A n).indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator (hm n),
        setIntegral_const, smul_eq_mul, mul_one] at hi
      exact (measureReal_eq_zero_iff (measure_ne_top μ _)).1 hi
    have hcover : ⋃ n, A n = univ := by
      apply eq_univ_of_forall
      intro z
      obtain ⟨n, hn⟩ := exists_nat_ge z.2.1
      exact mem_iUnion.2 ⟨n, hn⟩
    have hz := measure_iUnion_null_iff.2 hnull
    rw [hcover, measure_univ] at hz
    exact one_ne_zero hz
