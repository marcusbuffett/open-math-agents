import OMAStatements.S_mo_289317
import Mathlib

open OMA.S_mo_289317

open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_289317.main := by
  intro U Ω _ _ _ _ _ _ μ _ e eigenvalue _ S hS W hW
  have hfinite (h : {i | 0 < eigenvalue i}.Finite) : ∀ᵐ ω ∂μ, ∀ t, W t ω ∈ range S := by
    filter_upwards [hW.zero_coordinates] with ω hω
    intro t
    let a := fun i => normalizedCoordinate e eigenvalue W i t ω
    have ha : Memℓp a 2 := by
      apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
      apply summable_of_hasFiniteSupport
      apply h.subset
      intro i hi
      by_contra hnot
      have hzero : eigenvalue i = 0 := le_antisymm (le_of_not_gt hnot) zero_le
      simp [a, normalizedCoordinate, hzero] at hi
    let x := e.repr.symm (⟨a, ha⟩ : lp (fun _ : ℕ => ℝ) 2)
    refine ⟨x, e.repr.injective (Subtype.ext (funext fun i => ?_))⟩
    change e.repr (S x) i = e.repr (W t ω) i
    rw [hS, show e.repr x = (⟨a, ha⟩ : lp (fun _ : ℕ => ℝ) 2) from e.repr.apply_symm_apply _]
    change Real.sqrt (eigenvalue i) * a i = _
    by_cases hi : eigenvalue i = 0
    · simp [hi, hω t i hi]
    · unfold a normalizedCoordinate
      have hs : Real.sqrt (eigenvalue i : ℝ) ≠ 0 := by
        have : 0 < (eigenvalue i : ℝ) := by exact_mod_cast (pos_of_ne_zero hi)
        positivity
      field_simp
  have hinf (h : {i | 0 < eigenvalue i}.Infinite) (t : ℝ≥0) (ht : 0 < t) :
      ∀ᵐ ω ∂μ, W t ω ∉ range S := by
    let j := h.natEmbedding _
    let b (n : ℕ) := normalizedCoordinate e eigenvalue W (j n) t
    have hpos (n : ℕ) : 0 < eigenvalue (j n) := (j n).2
    have hlaw (n : ℕ) : HasLaw (b n) (gaussianReal 0 t) μ :=
      ((hW.coordinate_brownian _ (hpos n)).toIsPreBrownianReal).hasLaw_eval t
    have hmeas (n : ℕ) : Measurable (b n) := by
      unfold b normalizedCoordinate
      simp only [HilbertBasis.repr_apply_apply]
      exact (((innerSL ℝ (e (j n))).continuous.measurable).comp (hW.measurable_eval t)).div_const _
    let events (n : ℕ) := b n ⁻¹' Ioi 1
    have hmeas' (n : ℕ) : MeasurableSet (events n) := hmeas n measurableSet_Ioi
    have hind : iIndepFun b μ := (hW.independent_eval t).precomp j.injective
    have hind' : iIndepSet events μ :=
      (iIndepSet_iff_meas_biInter hmeas').2 fun s =>
        hind.measure_inter_preimage_eq_mul s (sets := fun _ => Ioi 1)
          (fun _ _ => measurableSet_Ioi)
    have heq (n : ℕ) : μ (events n) = gaussianReal 0 t (Ioi 1) := by
      rw [← (hlaw n).map_eq, Measure.map_apply (hmeas n) measurableSet_Ioi]
    have hne : gaussianReal 0 t (Ioi 1) ≠ 0 := by
      intro hz
      have hvol := (gaussianReal_absolutelyContinuous' 0 ht.ne') hz
      simp at hvol
    have hsum : (∑' n, μ (events n)) = ⊤ := by
      simp_rw [heq]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hne
    have hls : ∀ᵐ ω ∂μ, ω ∈ limsup events atTop := by
      rw [ae_mem_iff_measure_eq]
      · rw [measure_univ]
        exact measure_limsup_eq_one hmeas' hind' hsum
      · exact (MeasurableSet.measurableSet_limsup hmeas').nullMeasurableSet
    filter_upwards [hls] with ω hω
    rintro ⟨x, hx⟩
    have hxeq (n : ℕ) : b n ω = e.repr x (j n) := by
      unfold b normalizedCoordinate
      rw [← hx, hS]
      have hs : Real.sqrt (eigenvalue (j n) : ℝ) ≠ 0 := by
        have : 0 < (eigenvalue (j n) : ℝ) := by exact_mod_cast hpos n
        positivity
      field_simp
    have hsumx := (lp.memℓp (e.repr x)).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    have hseq : Summable (fun n => ‖e.repr x (j n)‖ ^ (2 : ENNReal).toReal) :=
      hsumx.comp_injective (Subtype.val_injective.comp j.injective)
    have hzero := hseq.tendsto_atTop_zero
    have hsmall := (tendsto_order.1 hzero).2 1 zero_lt_one
    rcases ((mem_limsup_iff_frequently_mem.1 hω).and_eventually hsmall).exists with ⟨n, hn, hn'⟩
    change 1 < b n ω at hn
    rw [hxeq n] at hn
    norm_num [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hn)] at hn'
    nlinarith
  refine ⟨⟨?_, hfinite⟩, hinf⟩
  intro hall
  by_contra h
  have hn := hinf h 1 zero_lt_one
  have he : ∀ᵐ ω ∂μ, False := by filter_upwards [hall, hn] with ω h₁ h₂ using h₂ (h₁ 1)
  exact IsProbabilityMeasure.ne_zero μ (by simpa using he)
