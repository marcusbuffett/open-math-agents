import OMAStatements.S_mo_408993
import Mathlib

open OMA.S_mo_408993 Filter

private theorem many_atoms (T : ℕ) (hT : 0 < T) :
    (T + 1) ^ 2 ≤ (latticeAtoms T).card := by
  let grid : Finset (ℤ × ℤ) :=
    Finset.Icc (T : ℤ) (2 * (T : ℤ)) ×ˢ Finset.Icc 0 (T : ℤ)
  have hgrid : grid ⊆ latticeAtoms T := by
    intro z hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
    have hx' := Finset.mem_Icc.mp hx
    have hy' := Finset.mem_Icc.mp hy
    have ht : (0 : ℤ) < T := by exact_mod_cast hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩,
        Finset.mem_Icc.mpr ⟨by linarith [hy'.1], by linarith [hy'.2]⟩⟩, ?_⟩
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx'.1) (show 0 ≤ z.1 + (T : ℤ) by linarith [hx'.1]),
        sq_nonneg z.2]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx'.2) (show 0 ≤ 2 * (T : ℤ) + z.1 by linarith [hx'.1]),
        mul_nonneg (sub_nonneg.mpr hy'.2) (show 0 ≤ (T : ℤ) + z.2 by linarith [hy'.1])]
  have hcount : grid.card = (T + 1) ^ 2 := by
    unfold grid
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc, pow_two]
    congr 1; omega
  rw [← hcount]
  exact Finset.card_le_card hgrid

theorem OMA.solution : type_of% @OMA.S_mo_408993.main := by
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  apply tendsto_atTop_mono _ hcast
  intro n
  have hT : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  change ((n + 1 : ℕ) : ℝ) ≤ ((latticeAtoms (n + 1)).card : ℝ) / ((n + 1 : ℕ) : ℝ)
  apply (le_div_iff₀ hT).mpr
  have hc : ((((n + 1 : ℕ) : ℝ) + 1) ^ 2) ≤ ((latticeAtoms (n + 1)).card : ℝ) := by
    exact_mod_cast many_atoms (n + 1) (Nat.succ_pos n)
  nlinarith
