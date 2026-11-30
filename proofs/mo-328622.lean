import OMAStatements.S_mo_328622

open OMA.S_mo_328622
open scoped BigOperators

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal InnerProductSpace

private theorem bounded_costs (μ ν : Measure ℝ) : BddBelow (costs μ ν) := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ, _, _, _, rfl⟩
  exact integral_nonneg fun _ => abs_nonneg _

private theorem couplingSum {n : ℕ} (μ ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (r : Fin n → ℝ) (hr : ∀ i, r i ∈ costs (μ i) (ν i)) :
    ∃ z ∈ costs (normalizedLaw μ) (normalizedLaw ν), z ≤ (∑ i, r i) / Real.sqrt n := by
  choose γ hμ hν hi hcost using hr
  have (i : Fin n) : IsProbabilityMeasure (γ i) := by
    refine ⟨?_⟩
    calc
      (γ i) Set.univ = ((γ i).map Prod.fst) Set.univ := by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
      _ = 1 := by rw [hμ, measure_univ]
  let P := Measure.pi γ
  let sum (x : Fin n → ℝ) : ℝ := (∑ i, x i) / Real.sqrt n
  let F (w : Fin n → ℝ × ℝ) := (sum (fun i => (w i).1), sum (fun i => (w i).2))
  have hsum : Measurable sum := by unfold sum; fun_prop
  have hF : Measurable F := by
    unfold F
    exact (hsum.comp (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i))).prodMk
      (hsum.comp (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)))
  have hfst : (P.map F).map Prod.fst = normalizedLaw μ := by
    have he : P.map (fun (w : Fin n → ℝ × ℝ) i => (w i).1) = Measure.pi μ := by
      rw [Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
      simp_rw [hμ]
    rw [Measure.map_map measurable_fst hF, normalizedLaw, ← he, Measure.map_map hsum (by fun_prop)]
    rfl
  have hsnd : (P.map F).map Prod.snd = normalizedLaw ν := by
    have he : P.map (fun (w : Fin n → ℝ × ℝ) i => (w i).2) = Measure.pi ν := by
      rw [Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
      simp_rw [hν]
    rw [Measure.map_map measurable_snd hF, normalizedLaw, ← he, Measure.map_map hsum (by fun_prop)]
    rfl
  have hc : Measurable cost := by unfold cost; fun_prop
  have hcoords (i : Fin n) : Integrable (fun w => cost (w i)) P :=
    (measurePreserving_eval γ i).integrable_comp_of_integrable (hi i)
  have hdom : Integrable (fun w => (∑ i, cost (w i)) / Real.sqrt n) P :=
    (integrable_finsetSum _ fun i _ => hcoords i).div_const _
  have hpoint (w : Fin n → ℝ × ℝ) :
      cost (F w) ≤ (∑ i, cost (w i)) / Real.sqrt n := by
    dsimp [cost, F, sum]
    rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← sum_sub_distrib]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)
  have h_int : Integrable (fun w => cost (F w)) P := by
    apply Integrable.mono' hdom (hc.comp hF).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun w => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cost (F w) from abs_nonneg _)] using hpoint w
  have hmap_int : Integrable cost (P.map F) :=
    (integrable_map_measure hc.aestronglyMeasurable hF.aemeasurable).mpr h_int
  refine ⟨_, ⟨P.map F, hfst, hsnd, hmap_int, rfl⟩, ?_⟩
  rw [integral_map hF.aemeasurable hc.aestronglyMeasurable]
  calc
    _ ≤ ∫ w, (∑ i, cost (w i)) / Real.sqrt n ∂P := integral_mono h_int hdom hpoint
    _ = _ := by
      rw [integral_div, integral_finsetSum _ (fun i _ => hcoords i)]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      calc
        _ = ∫ p, cost p ∂γ i := by
          rw [← (measurePreserving_eval γ i).map_eq,
            integral_map (measurable_pi_apply i).aemeasurable hc.aestronglyMeasurable]
        _ = r i := hcost i

private theorem gaussianNormalized (n : ℕ) (hn : 0 < n) (v : ℝ≥0) :
    normalizedLaw (fun _ : Fin n => gaussianReal 0 v) = gaussianReal 0 v := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq := Real.sq_sqrt hn'.le
  have : IsFiniteMeasure (normalizedLaw (fun _ : Fin n => gaussianReal 0 v)) := by
    unfold normalizedLaw
    infer_instance
  apply Measure.ext_of_charFun
  ext t
  let a := t / Real.sqrt n
  let P := Measure.pi (fun _ : Fin n => gaussianReal 0 v)
  have h1 : charFun (normalizedLaw (fun _ : Fin n => gaussianReal 0 v)) t =
      charFun (P.map (WithLp.toLp 2)) (WithLp.toLp 2 (fun _ : Fin n => a)) := by
    rw [charFun_apply_real, normalizedLaw, integral_map (by fun_prop) (by fun_prop),
      charFun, integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with w
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 2
    dsimp [a]
    push_cast
    rw [← mul_sum]
    ring
  rw [h1, charFun_pi]
  change (∏ _ : Fin n, charFun (gaussianReal 0 v) a) = _
  simp only [charFun_gaussianReal, Complex.ofReal_zero,
    ← Complex.exp_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsC : (Real.sqrt n : ℂ) ^ 2 = n := by exact_mod_cast hsq
  have hs0 : (Real.sqrt n : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hn').ne'
  dsimp [a]
  push_cast
  field_simp [hs0]
  rw [hsC]
  ring

private theorem transportBound (n : ℕ) (hn : 0 < n) (μ ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hne : ∀ i, (costs (μ i) (ν i)).Nonempty) :
    wassersteinOne (normalizedLaw μ) (normalizedLaw ν) ≤
      (∑ i, wassersteinOne (μ i) (ν i)) / Real.sqrt n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hn'
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε * Real.sqrt n / n
  have hδ : 0 < δ := div_pos (mul_pos hε hs) hn'
  have he (i : Fin n) : ∃ r ∈ costs (μ i) (ν i), r < wassersteinOne (μ i) (ν i) + δ :=
    exists_lt_of_csInf_lt (hne i) (by unfold wassersteinOne; linarith)
  choose r hr hlt using he
  obtain ⟨z, hz, hbound⟩ := couplingSum μ ν r hr
  refine (csInf_le (bounded_costs _ _) hz).trans (hbound.trans ?_)
  have hh := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => (hlt i).le)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  have hh' := div_le_div_of_nonneg_right hh hs.le
  have hδ' : (n : ℝ) * δ = ε * Real.sqrt n := by
    dsimp [δ]
    field_simp
  rw [hδ', add_div, mul_div_cancel_right₀ _ hs.ne'] at hh'
  exact hh'

theorem OMA.solution : type_of% @OMA.S_mo_328622.main := by
  constructor
  · intro n hn μ _ hne
    have h := transportBound n hn μ (fun _ => gaussianReal 0 1) hne
    rwa [gaussianNormalized n hn 1] at h
  · intro D hD C
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 ^ 2)
    have hn' : 0 < n := by exact_mod_cast (sq_nonneg (max C 0)).trans_lt hn
    have hC : C < Real.sqrt n := by
      have hs : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
      have hp := Real.sqrt_nonneg (n : ℝ)
      have hm : 0 ≤ max C 0 := le_max_right _ _
      have : max C 0 < Real.sqrt n := by nlinarith [hn, hs]
      exact (le_max_left _ _).trans_lt this
    let : Nonempty (Fin n) := ⟨⟨0, hn'⟩⟩
    let μ : Fin n → Measure ℝ := fun _ => gaussianReal 0 2
    refine ⟨n, hn', μ, fun _ => inferInstance, fun _ => integral_id_gaussianReal, ?_⟩
    have hne : gaussianReal 0 2 ≠ gaussianReal 0 1 := by
      intro h
      have he := (gaussianReal_ext_iff.mp h).2
      norm_num at he
    have hpos := hD _ _ hne
    change D (normalizedLaw (fun _ : Fin n => gaussianReal 0 2)) (gaussianReal 0 1) > _
    rw [gaussianNormalized n hn']
    simp only [μ, ciSup_const]
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn')
    exact (div_lt_iff₀ hs).mpr (by
      exact mul_lt_mul_of_pos_right hC hpos |>.trans_eq (mul_comm _ _))
