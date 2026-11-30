import OMAStatements.S_mo_224818

open MeasureTheory OMA.S_mo_224818
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_224818.main := by
  intro n μ _ g _ hg hi
  constructor
  · rintro ⟨ρ, rate, hrate, _, hf, hs, hcond⟩
    have hm : ρ.map Prod.snd = μ := by
      calc
        ρ.map Prod.snd = (ρ.map Prod.swap).map Prod.fst :=
          (Measure.map_map measurable_fst measurable_swap).symm
        _ = μ := by rw [hs, hf]
    have hsum := hcond Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ, one_mul, Measure.restrict_univ] at hsum
    have he := integral_map (μ := ρ) measurable_snd.aemeasurable
      (f := g) (hg.aestronglyMeasurable (μ := ρ.map Prod.snd))
    rw [hm] at he
    rw [← he] at hsum
    nlinarith
  · intro hzero
    let Δ : (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) := fun x => (x, x)
    have hΔ : Measurable Δ := measurable_id.prodMk measurable_id
    let half : ℝ≥0∞ := 2⁻¹
    let ρ := half • (μ.map Δ) + half • (μ.prod μ)
    have halfadd : half + half = 1 := by exact ENNReal.HolderConjugate.inv_add_inv_eq_one 2 2
    have hfin : half ≠ ∞ := by simp [half]
    have hhalf : half.toReal = 1 / 2 := by norm_num [half, ENNReal.toReal_inv]
    refine ⟨ρ, 1 / 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · dsimp [ρ]
      rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
        Measure.map_map measurable_fst hΔ, Measure.map_fst_prod, measure_univ, one_smul]
      change half • μ.map id + half • μ = μ
      rw [Measure.map_id, ← add_smul, halfadd, one_smul]
    · dsimp [ρ]
      rw [Measure.map_add _ _ measurable_swap, Measure.map_smul, Measure.map_smul,
        Measure.map_map measurable_swap hΔ, Measure.prod_swap]
      rfl
    · intro s hs
      let a : (Fin n → ℝ) → ℝ := s.indicator (fun _ => 1)
      have ha : Measurable a := measurable_const.indicator hs
      have hia : Integrable a μ := (integrable_const (1 : ℝ)).indicator hs
      let f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z => a z.1 * g z.2
      have hf : Measurable f := (ha.comp measurable_fst).mul (hg.comp measurable_snd)
      have hdiag : f ∘ Δ = s.indicator g := by
        funext x
        by_cases hx : x ∈ s <;> simp [f, Δ, a, hx]
      have hiD : Integrable f (μ.map Δ) := by
        rw [integrable_map_measure hf.aestronglyMeasurable hΔ.aemeasurable, hdiag]
        exact hi.indicator hs
      have hiP : Integrable f (μ.prod μ) := hia.mul_prod hi
      change (∫ z, f z ∂ρ) = _
      rw [integral_add_measure (hiD.smul_measure hfin) (hiP.smul_measure hfin),
        integral_smul_measure, integral_smul_measure, hhalf,
        integral_map hΔ.aemeasurable hf.aestronglyMeasurable]
      change (1 / 2 : ℝ) * (∫ x, (f ∘ Δ) x ∂μ) + (1 / 2 : ℝ) *
        (∫ z, a z.1 * g z.2 ∂μ.prod μ) = _
      rw [hdiag, integral_indicator hs, integral_prod_mul, hzero, mul_zero, mul_zero, add_zero]
      ring
