import OMAStatements.S_mo_188477

open OMA.S_mo_188477
open scoped BigOperators

open Set Finset MeasureTheory
open scoped ENNReal

private theorem map_continuous {d n : ℕ} (p : Fin n → Space d) :
    Continuous (barycenter p) :=
  (barycenter p).continuous_of_finiteDimensional

private theorem weighted_continuous {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) :
    Continuous fun w : Fin n → ℝ => ∑ i, w i * f (p i) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

private theorem smallest {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ)
    {x : Space d} (hx : x ∈ sampleHull p) :
    (∃ w : Fin n → ℝ, w ∈ stdSimplex ℝ (Fin n) ∧ barycenter p w = x ∧
      (∑ i, w i * f (p i)) = interpolant p f x) ∧
    (∀ w : Fin n → ℝ, w ∈ stdSimplex ℝ (Fin n) → barycenter p w = x →
      interpolant p f x ≤ ∑ i, w i * f (p i)) := by
  let F := stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x}
  let q (w : Fin n → ℝ) := ∑ i, w i * f (p i)
  have hne : F.Nonempty := by
    obtain ⟨w, hw, h⟩ := hx
    exact ⟨w, hw, h⟩
  have hc : IsCompact (q '' F) :=
    ((isCompact_stdSimplex ℝ _).inter_right (isClosed_singleton.preimage (map_continuous p))).image
      (weighted_continuous p f)
  obtain ⟨w, hw, he⟩ := hc.sInf_mem (hne.image q)
  exact ⟨⟨w, hw.1, hw.2, he⟩, fun v hv h => csInf_le hc.bddBelow ⟨v, ⟨hv, h⟩, rfl⟩⟩

private theorem interp_measurable {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) :
    Measurable (interpolant p f) := by
  apply measurable_of_Iic
  intro t
  let q (w : Fin n → ℝ) := ∑ i, w i * f (p i)
  let Y := barycenter p '' (stdSimplex ℝ (Fin n) ∩ q ⁻¹' Iic t)
  have hc : IsCompact Y :=
    ((isCompact_stdSimplex ℝ _).inter_right
      (isClosed_Iic.preimage (weighted_continuous p f))).image (map_continuous p)
  have hh : IsCompact (sampleHull p) :=
    (isCompact_stdSimplex ℝ _).image (map_continuous p)
  have he : interpolant p f ⁻¹' Iic t = Y ∪ (if 0 ≤ t then (sampleHull p)ᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ sampleHull p
    · have hm := smallest p f hx
      have hEq : x ∈ Y ↔ interpolant p f x ≤ t := by
        constructor
        · rintro ⟨w, ⟨hw, hq⟩, h⟩
          exact (hm.2 w hw h).trans hq
        · intro ht
          obtain ⟨w, hw, h, he⟩ := hm.1
          exact ⟨w, ⟨hw, he.trans_le ht⟩, h⟩
      by_cases ht : 0 ≤ t <;> simp [ht, hx, hEq]
    · have h0 : interpolant p f x = 0 := by
        have hempty : stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro w ⟨hw, he⟩
          exact hx ⟨w, hw, he⟩
        simp [interpolant, hempty]
      have hY : x ∉ Y := fun ⟨w, ⟨hw, _⟩, he⟩ => hx ⟨w, hw, he⟩
      by_cases ht : 0 ≤ t <;> simp [h0, ht, hx, hY]
  rw [he]
  apply hc.isClosed.measurableSet.union
  split_ifs
  · exact hh.isClosed.measurableSet.compl
  · exact MeasurableSet.empty

private theorem interp_le {d n : ℕ} (p : Fin n → Space d) (f g : Space d → ℝ)
    (B : ℝ) (hB : ∀ i, f (p i) - g (p i) ≤ B) {x : Space d}
    (hx : x ∈ sampleHull p) : interpolant p f x - interpolant p g x ≤ B := by
  obtain ⟨⟨w, hw, he, hg⟩, _⟩ := smallest p g hx
  have hf := (smallest p f hx).2 w hw he
  have h : (∑ i, w i * f (p i)) - (∑ i, w i * g (p i)) ≤ B := by
    rw [← sum_sub_distrib]
    calc
      (∑ i, (w i * f (p i) - w i * g (p i))) ≤ ∑ i, w i * B :=
        sum_le_sum fun i _ => by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hB i) (hw.1 i)
      _ = B := by rw [← sum_mul, hw.2, one_mul]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_188477.main := by
  classical
  intro d n p f g c₁ c₂ B hn _ hp _ _ hdist hB hdata
  let H := sampleHull p
  have hc : Convex ℝ H := (convex_stdSimplex ℝ _).linear_image (barycenter p)
  have hH : IsCompact H := (isCompact_stdSimplex ℝ _).image (map_continuous p)
  have hs (i : Fin n) : p i ∈ H := by
    refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
    simp [barycenter, LinearMap.sum_apply, Pi.single_apply]
  have hbox : H ⊆ Set.Icc 0 1 := by
    rintro x ⟨w, hw, rfl⟩
    have hvalue (j : Fin d) : barycenter p w j = ∑ i, w i * p i j := by
      simp [barycenter, LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro j
      rw [hvalue j]
      exact sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hp i).1 j)
    · intro j
      rw [hvalue j]
      change _ ≤ (1 : ℝ)
      rw [← hw.2]
      exact sum_le_sum fun i _ => by
        simpa using mul_le_mul_of_nonneg_left ((hp i).2 j : p i j ≤ 1) (hw.1 i)
  have hcount : sampleCount p H = n := by simp [sampleCount, hs]
  have hvol := (hdist H hc hbox (by simpa [hcount] using hn)).2
  rw [hcount, mul_div_cancel_left₀ _ (by exact_mod_cast (show n ≠ 0 by omega))] at hvol
  have : IsFiniteMeasure (volume.restrict H) := ⟨by simpa using hH.measure_lt_top (μ := volume)⟩
  have hb (x : Space d) (hx : x ∈ H) :
      (interpolant p f x - interpolant p g x)^2 ≤ B^2 := by
    have h₁ := interp_le p f g B (fun i => (le_abs_self _).trans (hdata i)) hx
    have h₂ := interp_le p g f B (fun i => by linarith [(neg_le_abs (f (p i) - g (p i))).trans (hdata i)]) hx
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact abs_le.mpr ⟨by linarith, h₁⟩)
  have hmeas : Measurable (fun x => (interpolant p f x - interpolant p g x)^2) :=
    ((interp_measurable p f).sub (interp_measurable p g)).pow_const _
  have hint : IntegrableOn (fun x => (interpolant p f x - interpolant p g x)^2) H := by
    apply Integrable.mono' (integrable_const (B^2)) hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hH.isClosed.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (interpolant p f x - interpolant p g x))]
    exact hb x hx
  refine ⟨hint, ?_⟩
  calc
    (∫ x in H, (interpolant p f x - interpolant p g x)^2) ≤ ∫ _ in H, B^2 := by
      apply integral_mono_ae hint (integrable_const _)
      filter_upwards [ae_restrict_mem hH.isClosed.measurableSet] with x hx using hb x hx
    _ ≤ c₂ * B^2 := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hvol (sq_nonneg _)
