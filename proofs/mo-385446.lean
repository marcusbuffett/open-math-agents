import OMAStatements.S_mo_385446
import Mathlib

open MeasureTheory Filter Finset Set OMA.S_mo_385446
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_385446.main := by
  intro Ω _ μ _ ℱ Y p hp hadapt hint hinc hcond m N
  let L := likelihood Y p
  have hstep (i : ℕ) :
      L (i + 1) = L i * (fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)) := by
    funext ω
    dsimp [L, likelihood, score, precision]
    rw [sum_range_succ, sum_range_succ, ← Real.exp_add]
    congr 1
    ring
  have hs : Supermartingale L ℱ μ := by
    apply supermartingale_nat hadapt hint
    intro i
    have hi : Integrable (L (i + 1)) μ := hint (i + 1)
    change μ[L (i + 1) | ℱ i] ≤ᵐ[μ] L i
    rw [hstep] at hi ⊢
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hadapt i) hi (hinc i), hcond i]
      with ω he hle
    change μ[L i * (fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)) | ℱ i] ω ≤ L i ω
    rw [he]
    change L i ω * μ[(fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)) | ℱ i] ω ≤ L i ω
    have hnn : 0 ≤ L i ω := Real.exp_nonneg _
    change μ[(fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)) | ℱ i] ω ≤ (1 : ℝ) at hle
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hnn
  let c := Real.exp (precision p m / 8)
  have hc : 0 < c := Real.exp_pos _
  let τ (ω : Ω) : ℕ∞ := (hittingBtwn L (Ici c) 0 N ω : ℕ)
  have hτ : IsStoppingTime ℱ τ :=
    hadapt.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hτN (ω : Ω) : τ ω ≤ N := by
    change (↑(hittingBtwn L (Ici c) 0 N ω) : ℕ∞) ≤ (N : ℕ∞)
    exact_mod_cast (hittingBtwn_le (u := L) (s := Ici c) (n := 0) (m := N) ω)
  let Z := stoppedValue L τ
  have hZ : Integrable Z μ := integrable_stoppedValue ℕ hτ hint hτN
  have hZ0 : 0 ≤ᵐ[μ] Z := Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  have hZ1 : (∫ ω, Z ω ∂μ) ≤ 1 := by
    have he := hs.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hτ
      (fun ω ↦ bot_le) hτN
    have h0 : (fun ω ↦ L 0 ω) = 1 := by
      funext ω
      simp [L, likelihood, score, precision]
    change (∫ ω, -(L 0 ω) ∂μ) ≤ (∫ ω, -(Z ω) ∂μ) at he
    rw [integral_neg, integral_neg, h0] at he
    change -(∫ _ : Ω, (1 : ℝ) ∂μ) ≤ -(∫ ω, Z ω ∂μ) at he
    have hone : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 := by simp
    rw [hone] at he
    linarith
  have hP : Monotone (precision p) := by
    apply monotone_nat_of_le_succ
    intro i
    simp [precision, sum_range_succ, hp]
  have hsubset : {ω | ∃ n ∈ Set.Icc m N, precision p n / 2 ≤ score Y n ω} ⊆
      {ω | c ≤ Z ω} := by
    rintro ω ⟨n, hn, hscore⟩
    apply stoppedValue_hittingBtwn_mem
    refine ⟨n, ⟨Nat.zero_le n, hn.2⟩, ?_⟩
    apply Real.exp_le_exp.mpr
    linarith [hP hn.1]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hZ0 hZ c
  have htail : μ.real {ω | c ≤ Z ω} ≤ 1 / c := by
    apply (le_div_iff₀ hc).2
    simpa [mul_comm] using hmarkov.trans hZ1
  exact (measureReal_mono hsubset).trans (htail.trans_eq (by dsimp [c]; rw [Real.exp_neg, one_div]))
