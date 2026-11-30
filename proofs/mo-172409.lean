import OMAStatements.S_mo_172409

open OMA.S_mo_172409
open scoped BigOperators

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_172409.main := by
  classical
  intro V Ω _ _ loc hloc μ _ draw p hdraw hi hp S
  let H := convexHull ℝ (loc '' (S : Set V))
  have hfinite : (H.extremePoints ℝ).Finite :=
    (S.finite_toSet.image loc).subset extremePoints_convexHull_subset
  have hH : convexHull ℝ (H.extremePoints ℝ) = H := by
    have h := closure_convexHull_extremePoints
      ((S.finite_toSet.image loc).isCompact_convexHull ℝ)
      (convex_convexHull ℝ (loc '' (S : Set V)))
    rwa [(hfinite.isClosed_convexHull ℝ).closure_eq] at h
  let test (i : V) : Set Bool :=
    if loc i ∈ H.extremePoints ℝ then {true}
    else if loc i ∉ H then {false} else univ
  have htest (i : V) : MeasurableSet (test i) := by
    dsimp [test]
    split_ifs <;> simp
  have hset : {ω | sampleHull loc draw ω = H} = ⋂ i, draw i ⁻¹' test i := by
    ext ω
    change sampleHull loc draw ω = H ↔ ω ∈ ⋂ i, draw i ⁻¹' test i
    rw [mem_iInter]
    constructor
    · intro h i
      change draw i ω ∈ test i
      by_cases hex : loc i ∈ H.extremePoints ℝ
      · have hh : loc i ∈ (sampleHull loc draw ω).extremePoints ℝ := by simpa [h] using hex
        obtain ⟨j, hj, hij⟩ := extremePoints_convexHull_subset hh
        simpa [test, hex, hloc hij] using hj
      by_cases hout : loc i ∉ H
      · have hh : draw i ω ≠ true := by
          intro hs
          have hm : loc i ∈ sampleHull loc draw ω :=
            subset_convexHull ℝ _ ⟨i, hs, rfl⟩
          rw [h] at hm
          exact hout hm
        simpa only [test, if_neg hex, if_pos hout, mem_singleton_iff] using Bool.eq_false_iff.mpr hh
      · simp only [test, if_neg hex, if_neg hout, mem_univ]
    · intro h
      refine le_antisymm (convexHull_min ?_ (convex_convexHull _ _)) ?_
      · rintro _ ⟨i, hs, rfl⟩
        by_contra hout
        have hne : loc i ∉ H.extremePoints ℝ := fun hh => hout (extremePoints_subset hh)
        have ht : draw i ω = false := by simpa [test, hne, hout] using h i
        simp_all
      · rw [← hH]
        apply convexHull_mono
        rintro x hx
        obtain ⟨i, _, rfl⟩ := extremePoints_convexHull_subset hx
        exact ⟨i, by simpa [test, hx] using h i, rfl⟩
  change μ.real _ = ∏ i : V, _
  rw [hset]
  have hprod : μ (⋂ i, draw i ⁻¹' test i) = ∏ i, μ (draw i ⁻¹' test i) := by
    simpa using hi.measure_inter_preimage_eq_mul Finset.univ (sets := test) (fun i _ => htest i)
  simp only [measureReal_def, hprod, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  change μ.real (draw i ⁻¹' test i) =
    if loc i ∈ H.extremePoints ℝ then p else if loc i ∉ H then 1 - p else 1
  by_cases h : loc i ∈ H.extremePoints ℝ
  · simpa only [test, if_pos h] using hp i
  by_cases h' : loc i ∉ H
  · simp only [test, if_neg h, if_pos h']
    have hc : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
      ext b
      cases b <;> simp
    rw [hc, preimage_compl, measureReal_compl ((hdraw i) (measurableSet_singleton _)),
      probReal_univ, hp]
  · simp only [test, if_neg h, if_neg h', preimage_univ, probReal_univ]
