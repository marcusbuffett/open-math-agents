import OMAStatements.S_mo_20171
import Mathlib

open MeasureTheory Set OMA.S_mo_20171

theorem OMA.solution : type_of% @OMA.S_mo_20171.main := by
  classical
  intro m n g L hg hosc f S M
  let U := ⋃ a : Grid m n, cell a
  have hcell (a : Grid m n) : MeasurableSet (cell a) :=
    MeasurableSet.pi (Set.to_countable Set.univ) (fun _ _ ↦ measurableSet_Ico)
  have hvol (a : Grid m n) : volume (cell a) = 1 := by
    simpa [cell] using
      (Real.volume_pi_Ico (a := anchor a) (b := fun i ↦ anchor a i + 1))
  have hmem (a : Grid m n) (x : Fin m → ℝ) :
      x ∈ cell a ↔ ∀ i, x i ∈ Ico (anchor a i) (anchor a i + 1) := by
    simp [cell]
  have hnonneg (a : Grid m n) (i : Fin m) : 0 ≤ anchor a i := by
    simp [anchor]
  have hfloor {a : Grid m n} {x : Fin m → ℝ} (hx : x ∈ cell a) (i : Fin m) :
      ⌊x i⌋₊ = (a.val i : ℕ) := by
    have h := (hmem a x).mp hx i
    exact (Nat.floor_eq_iff ((hnonneg a i).trans h.1)).2 h
  have hd : Pairwise (fun (a b : Grid m n) ↦ Disjoint (cell a) (cell b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hab (Subtype.ext (funext fun i ↦ Fin.ext ((hfloor hx i).symm.trans (hfloor hy i))))
  have hsmall : simplex m n ⊆ U := by
    intro x hx
    have ha : (∑ i, ⌊x i⌋₊) ≤ n := by
      exact_mod_cast (calc
        (∑ i, (⌊x i⌋₊ : ℝ)) ≤ ∑ i, x i := Finset.sum_le_sum fun i _ ↦ Nat.floor_le (hx.1 i)
        _ ≤ (n : ℝ) := hx.2)
    let a : Grid m n := ⟨fun i ↦ ⟨⌊x i⌋₊, Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := fun j ↦ ⌊x j⌋₊) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans ha)⟩,
      ha⟩
    exact mem_iUnion.mpr ⟨a, (hmem a x).mpr fun i ↦ ⟨Nat.floor_le (hx.1 i), Nat.lt_floor_add_one _⟩⟩
  have hlarge : U ⊆ simplex m ((n : ℝ) + m) := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    have hc := (hmem a x).mp ha
    refine ⟨fun i ↦ (hnonneg a i).trans (hc i).1, ?_⟩
    calc
      (∑ i, x i) ≤ ∑ i, (anchor a i + 1) := Finset.sum_le_sum fun i _ ↦ (hc i).2.le
      _ ≤ (n : ℝ) + m := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        gcongr
        unfold anchor
        exact_mod_cast a.property
  have hf : Measurable f := (hg.exp).ennreal_ofReal
  have hpoint (a : Grid m n) (x : Fin m → ℝ) (hx : x ∈ cell a) :
      f x ≤ M * f (anchor a) ∧ f (anchor a) ≤ M * f x := by
    have h := abs_le.mp (hosc a x hx)
    constructor <;>
      change ENNReal.ofReal (Real.exp _) ≤ ENNReal.ofReal (Real.exp L) * ENNReal.ofReal (Real.exp _) <;>
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add] <;>
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [h.1, h.2]))
  have hsum : (∫⁻ x in U, f x) = ∑ a : Grid m n, ∫⁻ x in cell a, f x := by
    rw [lintegral_iUnion hcell hd, tsum_fintype]
  constructor
  · calc
      (∫⁻ x in simplex m n, f x) ≤ ∫⁻ x in U, f x := lintegral_mono_set hsmall
      _ = ∑ a : Grid m n, ∫⁻ x in cell a, f x := hsum
      _ ≤ ∑ a : Grid m n, M * f (anchor a) := by
        apply Finset.sum_le_sum
        intro a _
        simpa [lintegral_const, hvol] using
          (setLIntegral_mono' (μ := volume) (hcell a) (fun x hx ↦ (hpoint a x hx).1))
      _ = M * S := (Finset.mul_sum ..).symm
  · calc
      S ≤ ∑ a : Grid m n, M * ∫⁻ x in cell a, f x := by
        apply Finset.sum_le_sum
        intro a _
        rw [← lintegral_const_mul _ hf]
        simpa [lintegral_const, hvol] using
          (setLIntegral_mono' (μ := volume) (hcell a) (fun x hx ↦ (hpoint a x hx).2))
      _ = M * (∫⁻ x in U, f x) := by rw [hsum, Finset.mul_sum]
      _ ≤ M * (∫⁻ x in simplex m ((n : ℝ) + m), f x) :=
        mul_le_mul_right (lintegral_mono_set hlarge) _
