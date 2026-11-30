import OMAStatements.S_mo_304136
import Mathlib

open Filter Set OMA.S_mo_304136
open scoped BigOperators Topology

theorem OMA.solution : type_of% @OMA.S_mo_304136.main := by
  intro n a
  refine ⟨?_, ?_, by simp⟩
  · intro s
    have h (i j : Fin n) :
        HasFDerivAt (𝕜 := ℝ) (fun x : Fin n → ℝ ↦
          (if i = j then (if s i then 1 else -1) else a s i j) * x i * x j) 0 0 := by
      let c : ℝ := if i = j then (if s i then 1 else -1) else a s i j
      have hi : HasFDerivAt (𝕜 := ℝ) (fun x : Fin n → ℝ ↦ c * x i)
          (c • ContinuousLinearMap.proj i) 0 := by
        simpa using (hasFDerivAt_apply (𝕜 := ℝ) i (0 : Fin n → ℝ)).const_mul c
      have hj := hasFDerivAt_apply (𝕜 := ℝ) j (0 : Fin n → ℝ)
      change HasFDerivAt (𝕜 := ℝ) (fun x : Fin n → ℝ ↦ c * x i * x j) 0 0
      simpa only [Pi.mul_def, Pi.zero_apply, mul_zero, zero_smul, add_zero] using hi.mul hj
    unfold landscape
    simpa only [Finset.sum_const_zero] using
      HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ h i j))
  · have hdiag (s : Fin n → Bool) (i : Fin n) (t : ℝ) :
        landscape (a s) s (Pi.single i t) = (if s i then 1 else -1) * t ^ 2 := by
      unfold landscape
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [pow_two]
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    have hsub : {s : Fin n → Bool | IsLocalMin (landscape (a s) s) 0} ⊆ {fun _ ↦ true} := by
      intro s hs
      apply Set.mem_singleton_iff.mpr
      funext i
      by_contra hi
      have hz : s i = false := Bool.eq_false_of_not_eq_true hi
      let line : ℝ → Fin n → ℝ := fun t ↦ Pi.single i t
      have hline : ContinuousAt line 0 := by
        apply Continuous.continuousAt
        apply continuous_pi
        intro j
        by_cases hij : j = i
        · subst j
          simp only [line, Pi.single_eq_same]
          exact continuous_id
        · simpa [line, Pi.single_eq_of_ne hij] using
            (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))
      have hs' : IsLocalMin (landscape (a s) s) (line 0) := by
        simpa [line] using hs
      have h := hs'.comp_continuous hline
      obtain ⟨l, u, hlu, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
      have ht : u / 2 ∈ Ioo l u := ⟨by linarith [hlu.1, hlu.2], by linarith [hlu.2]⟩
      have hh := hI ht
      change landscape (a s) s (Pi.single i 0) ≤ landscape (a s) s (Pi.single i (u / 2)) at hh
      rw [hdiag, hdiag, hz] at hh
      norm_num at hh
      nlinarith [sq_pos_of_pos (show 0 < u / 2 by linarith [hlu.2])]
    simpa using Set.ncard_le_ncard hsub (Set.finite_singleton _)
