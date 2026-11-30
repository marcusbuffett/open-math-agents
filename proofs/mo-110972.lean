import OMAStatements.S_mo_110972

open OMA.S_mo_110972
open scoped BigOperators

open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_110972.main := by
  classical
  intro X _ N A hA hcover hlocal
  choose μ hp ha hpos using hlocal
  let w (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (n + 1)
  have hw (n : ℕ) : w n ≠ 0 := by
    dsimp [w]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  let ν : Measure X := Measure.sum fun n => w n • μ n
  have hzero (E : Set X) : ν E = 0 ↔ ∀ n, μ n E = 0 := by
    simp [ν, Measure.sum_apply_eq_zero, Measure.smul_apply, hw]
  refine ⟨ν, ⟨?_⟩, ?_, ?_⟩
  · rw [show ν = Measure.sum (fun n => w n • μ n) by rfl,
      Measure.sum_apply _ MeasurableSet.univ]
    have hmass (i : ℕ) : μ i univ = 1 := (hp i).measure_univ
    simp only [Measure.smul_apply, hmass, smul_eq_mul, mul_one, w,
      ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (show (2 : ℝ≥0∞) ≠ 0 by norm_num) ENNReal.ofNat_ne_top
  · intro E hE hν
    have hex : ∃ n, μ n E ≠ 0 := by
      by_contra! hall
      exact hν ((hzero E).2 hall)
    obtain ⟨n, hn⟩ := hex
    obtain ⟨F, hFE, hF, hpF, hpDiff⟩ := ha n E hE hn
    exact ⟨F, hFE, hF, fun h => hpF ((hzero F).1 h n),
      fun h => hpDiff ((hzero (E \ F)).1 h n)⟩
  · intro E hE hz
    by_contra hEN
    obtain ⟨n, hn⟩ := hcover E hE hEN
    exact hpos n (le_zero_iff.mp ((measure_mono hn).trans_eq ((hzero E).1 hz n)))
