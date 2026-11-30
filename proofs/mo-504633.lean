import OMAStatements.S_mo_504633
import Mathlib

open MeasureTheory Metric Set
open scoped Pointwise

private theorem volume_dilate {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {a : ℝ} (ha : 0 ≤ a) (K : Set (EuclideanSpace ℝ (Fin n))) :
    (volume ((fun x => c + a • (x - c)) '' K)).toReal =
      a ^ n * (volume K).toReal := by
  have hs : (fun x => c + a • (x - c)) '' K = c +ᵥ (a • ((-c) +ᵥ K)) := by
    ext x
    simp [Set.mem_vadd_set, Set.mem_smul_set, sub_eq_neg_add]
  rw [hs, measure_vadd, Measure.addHaar_smul_of_nonneg _ ha, measure_vadd,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha _)]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hK hconv c d r ρ R hr hρ hR hin hout
  let a := 1 + r / ρ
  let b := 1 + r / R
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have low : (fun x => d + b • (x - d)) '' K ⊆ K + closedBall 0 r := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, hx, (r / R) • (x - d), ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr hR.le), ← dist_eq_norm]
      have hxd := mem_closedBall.mp (hout hx)
      calc
        r / R * dist x d ≤ r / R * R := mul_le_mul_of_nonneg_left hxd (by positivity)
        _ = r := div_mul_cancel₀ _ hR.ne'
    · dsimp [b]
      rw [add_smul, one_smul]
      abel
  have high : K + closedBall 0 r ⊆ (fun x => c + a • (x - c)) '' K := by
    intro z hz
    rcases Set.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    by_cases hr0 : r = 0
    · rw [hr0, closedBall_zero] at hy
      have hy0 : y = 0 := hy
      exact ⟨x, hx, by simp [a, hr0, hy0]⟩
    have hrp := lt_of_le_of_ne hr (Ne.symm hr0)
    have hpt : c + (ρ / r) • y ∈ K := by
      apply hin
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hρ.le hr)]
      have hn : ‖y‖ ≤ r := by simpa [mem_closedBall] using hy
      calc
        ρ / r * ‖y‖ ≤ ρ / r * r := mul_le_mul_of_nonneg_left hn (by positivity)
        _ = ρ := div_mul_cancel₀ _ hr0
    have heq : a⁻¹ + (r / ρ) / a = 1 := by
      rw [inv_eq_one_div, ← add_div]
      exact div_self ha.ne'
    refine ⟨a⁻¹ • x + ((r / ρ) / a) • (c + (ρ / r) • y),
      hconv hx hpt (by positivity) (by positivity) heq, ?_⟩
    dsimp only
    rw [sub_eq_add_neg, smul_add, smul_add, smul_smul, mul_inv_cancel₀ ha.ne',
      one_smul, smul_smul, mul_div_cancel₀ _ ha.ne', smul_add, smul_smul, smul_neg]
    have hrho : r / ρ * (ρ / r) = 1 := by field_simp
    rw [hrho, one_smul]
    have hac : a • c = c + (r / ρ) • c := by simp [a, add_smul]
    rw [hac]
    abel
  have hc : IsCompact (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    hK.add (isCompact_closedBall _ _)
  have hd : IsCompact ((fun x : EuclideanSpace ℝ (Fin n) => c + a • (x - c)) '' K) :=
    hK.image (by fun_prop)
  have hl := ENNReal.toReal_mono (hc.measure_lt_top (μ := volume)).ne (measure_mono low)
  have hu := ENNReal.toReal_mono (hd.measure_lt_top (μ := volume)).ne (measure_mono high)
  rw [volume_dilate d hb K] at hl
  rw [volume_dilate c ha.le K] at hu
  constructor
  · dsimp [b] at hl
    linarith
  · dsimp [a] at hu
    linarith
