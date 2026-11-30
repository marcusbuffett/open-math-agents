import OMAStatements.S_mo_194392
import Mathlib

open MeasureTheory OMA.S_mo_194392

private theorem centered_integral (f : ℝ → ℝ) (hf : Continuous f)
    (a b : ℝ) (hab : a < b) :
    (∫ s in a..b, (f s - center f a b)^2) =
      (∫ s in a..b, (f s)^2) - (b - a) * (center f a b)^2 := by
  let m := center f a b
  have hmass : (∫ s in a..b, f s) = (b - a) * m := by
    dsimp [m, center]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
  have hf₂ : Continuous fun s => (f s)^2 := hf.pow 2
  have hf₁ : Continuous fun s => (2 * m) * f s := continuous_const.mul hf
  calc
    (∫ s in a..b, (f s - m)^2) =
        ∫ s in a..b, (f s)^2 - (2 * m) * f s + m^2 := by
          congr 1
          funext s
          ring
    _ = (∫ s in a..b, (f s)^2) - (2 * m) * (∫ s in a..b, f s) +
          (b - a) * m^2 := by
          rw [intervalIntegral.integral_add (f := fun s => (f s)^2 - (2 * m) * f s) (g := fun _ => m^2)
            ((hf₂.sub hf₁).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
            intervalIntegral.integral_sub (hf₂.intervalIntegrable _ _) (hf₁.intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    _ = _ := by rw [hmass]; ring

private theorem split_integral (f : ℝ → ℝ) (hf : Continuous f)
    (P L : ℝ) (hp : 0 < P) (hl : P < L) :
    (∫ s in 0..L, (f s - center f 0 L)^2) =
      (∫ s in 0..P, (f s - center f 0 P)^2) +
        (∫ s in P..L, (f s - center f P L)^2) +
        P * (L - P) / L * (center f 0 P - center f P L)^2 := by
  have hL := hp.trans hl
  have hsum : (∫ s in 0..P, f s) + (∫ s in P..L, f s) = ∫ s in 0..L, f s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hsum₂ : (∫ s in 0..P, (f s)^2) + (∫ s in P..L, (f s)^2) = ∫ s in 0..L, (f s)^2 :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hf.pow 2).intervalIntegrable _ _) ((hf.pow 2).intervalIntegrable _ _)
  rw [centered_integral f hf 0 L hL, centered_integral f hf 0 P hp,
    centered_integral f hf P L hl, ← hsum₂]
  simp only [center, sub_zero, ← hsum]
  field_simp [ne_of_gt hL, ne_of_gt hp, ne_of_gt (sub_pos.mpr hl)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_194392.main := by
  intro X Y L P hX hY hP hL
  have split (a b : ℝ) : inertia X Y a b =
      (∫ s in a..b, (X s - center X a b)^2) + ∫ s in a..b, (Y s - center Y a b)^2 := by
    exact intervalIntegral.integral_add
      (((hX.sub continuous_const).pow 2).intervalIntegrable _ _)
      (((hY.sub continuous_const).pow 2).intervalIntegrable _ _)
  rw [split 0 L, split 0 P, split P L, split_integral X hX P L hP hL,
    split_integral Y hY P L hP hL]
  ring
