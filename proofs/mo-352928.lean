import OMAStatements.S_mo_352928

open MeasureTheory Set
open scoped ENNReal BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_352928.main := by
  classical
  intro ι f
  constructor
  · rintro ⟨s, hfin, hne, hf⟩
    let t := hfin.toFinset
    have ht : t.Nonempty := by simpa [t] using hne
    have htc : (t.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht.card_pos.ne'
    let ν : Measure (AddCircle (1 : ℝ)) := ∑ x ∈ t, Measure.dirac x
    let μ := (t.card : ℝ≥0∞)⁻¹ • ν
    have hprob : IsProbabilityMeasure μ := by
      constructor
      simp [μ, ν, Measure.finsetSum_apply, ENNReal.inv_mul_cancel htc (ENNReal.natCast_ne_top _)]
    have hinv (i : ι) : Measure.map (f i) μ = μ := by
      have hti : t.map (f i).toEquiv.toEmbedding = t := by
        ext x
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        change x ∈ f i '' (t : Set _) ↔ x ∈ (t : Set _)
        simp [t, hf i]
      dsimp [μ, ν]
      rw [Measure.map_smul, Measure.map_finset_sum (f i).continuous.measurable.aemeasurable]
      simp_rw [Measure.map_dirac' (f i).continuous.measurable]
      congr 1
      conv_rhs => rw [← hti, Finset.sum_map]
      rfl
    obtain ⟨x, hx⟩ := ht
    have hp : 0 < μ {x} := by
      have hle : Measure.dirac x {x} ≤ ν {x} := by
        dsimp [ν]
        rw [Measure.finsetSum_apply]
        exact Finset.single_le_sum (f := fun a => Measure.dirac a {x}) (fun _ _ => zero_le) hx
      have hpν : 0 < ν {x} := lt_of_lt_of_le (by simp) hle
      exact ENNReal.mul_pos (by simp) hpν.ne'
    exact ⟨μ, hprob, hinv, x, hp⟩
  · rintro ⟨μ, hprob, hμ, x, hx⟩
    let s : Set (AddCircle (1 : ℝ)) := {y | μ {y} = μ {x}}
    have hne : s.Nonempty := ⟨x, rfl⟩
    have hfin : s.Finite := by
      by_contra hn
      let e := Set.Infinite.natEmbedding s hn
      let a : ℕ → AddCircle (1 : ℝ) := fun n => (e n).1
      have hinj : Function.Injective a := Subtype.val_injective.comp e.injective
      have hdisj : Pairwise (fun i j => Disjoint ({a i} : Set (AddCircle (1 : ℝ))) {a j}) := by
        intro i j hij
        simp [hinj.ne hij]
      have hmass : μ (⋃ n, ({a n} : Set (AddCircle (1 : ℝ)))) = ∞ := by
        rw [measure_iUnion hdisj (fun _ => measurableSet_singleton _)]
        have hall (n : ℕ) : μ {a n} = μ {x} := (e n).2
        simp [hall, ENNReal.tsum_const_eq_top_of_ne_zero hx.ne']
      have hle := measure_mono (μ := μ) (subset_univ (⋃ n, ({a n} : Set (AddCircle (1 : ℝ)))))
      rw [hmass, measure_univ] at hle
      exact (not_le_of_gt ENNReal.one_lt_top) hle
    refine ⟨s, hfin, hne, fun i => ?_⟩
    have hmass (y : AddCircle (1 : ℝ)) : μ {f i y} = μ {y} := by
      have hp : f i ⁻¹' {f i y} = {y} := by
        ext z
        simp [(f i).injective.eq_iff]
      calc
        μ {f i y} = Measure.map (f i) μ {f i y} := by rw [hμ i]
        _ = μ {y} := by rw [Measure.map_apply (f i).continuous.measurable (measurableSet_singleton _), hp]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change μ {f i z} = μ {x}
      exact (hmass z).trans hz
    · intro hy
      refine ⟨(f i).symm y, ?_, (f i).apply_symm_apply y⟩
      change μ {(f i).symm y} = μ {x}
      rw [← hmass ((f i).symm y), (f i).apply_symm_apply]
      exact hy
