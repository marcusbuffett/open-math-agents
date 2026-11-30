import OMAStatements.S_mo_314531
import Mathlib

open OMA.S_mo_314531
open scoped InnerProductSpace

private lemma rank_of_positive (n : ℕ) (hn : 0 < n) :
    IsGreatest {k : ℕ | Admits n k} 1 := by
  let _ : InnerProductSpace ℝ (E n) := InnerProductSpace.complexToReal
  constructor
  · refine ⟨fun _ x => Complex.I • x, ?_, ?_⟩
    · intro i
      exact (ContinuousLinearMap.lsmul ℂ ℂ Complex.I : E n →L[ℂ] E n).restrictScalars ℝ |>.contDiff
    · intro x hx
      refine ⟨?_, ?_, ?_⟩
      · intro i
        exact real_inner_I_smul_self ℂ x
      · rw [linearIndependent_unique_iff]
        exact smul_ne_zero Complex.I_ne_zero (by intro h; simp [h] at hx)
      · intro i j hij
        exact (hij (Subsingleton.elim _ _)).elim
  · rintro k ⟨V, _, hV⟩
    by_contra! h
    let x : E n := EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1
    have hx : ‖x‖ = 1 := by simp [x]
    obtain ⟨_, hi, hgram⟩ := hV x hx
    let j : Fin 2 → Fin k := Fin.castLE h
    have hj : Function.Injective j := Fin.castLE_injective h
    have hpair := linearIndependent_fin2.mp (hi.comp j hj)
    let u := V (j 1) x
    let v := V (j 0) x
    have hu : u ≠ 0 := hpair.1
    have hv : v ≠ 0 := hi.ne_zero _
    have hz := hgram (j 1) (j 0) (fun he => (by decide : (1 : Fin 2) ≠ 0) (hj he))
    change ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 = 0 at hz
    have habs : ‖⟪u, v⟫_ℝ‖ = ‖u‖ * ‖v‖ := by
      have hs : ⟪u, v⟫_ℝ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by rw [mul_pow]; linarith
      simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        using (sq_eq_sq_iff_abs_eq_abs _ _).mp hs
    obtain ⟨a, _, ha⟩ := (norm_inner_eq_norm_iff hu hv).mp habs
    exact hpair.2 a ha.symm

theorem OMA.solution : type_of% @OMA.S_mo_314531.main :=
  ⟨rank_of_positive 2 (by decide), rank_of_positive 4 (by decide)⟩
