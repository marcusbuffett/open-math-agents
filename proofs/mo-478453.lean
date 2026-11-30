import OMAStatements.S_mo_478453
import Mathlib

open MeasureTheory Set Filter
open scoped Topology

open OMA.S_mo_478453

private theorem affine_growth (l : Plane →L[ℝ] ℝ) (c : ℝ) :
    LinearGrowth (fun x => l x + c) := by
  refine ⟨‖l‖ + |c|, by positivity, fun x => ?_⟩
  calc
    |l x + c| ≤ |l x| + |c| := abs_add_le _ _
    _ ≤ ‖l‖ * ‖x‖ + |c| := add_le_add (by simpa [Real.norm_eq_abs] using l.le_opNorm x) le_rfl
    _ ≤ (‖l‖ + |c|) * (1 + ‖x‖) := by
      nlinarith [norm_nonneg l, mul_nonneg (abs_nonneg c) (norm_nonneg x)]

private theorem norm_max_le (a b : ℝ) : |max a b| ≤ |a| + |b| := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    linarith [abs_nonneg a]
  · rw [max_eq_left hba]
    linarith [abs_nonneg b]

private theorem growth_max {f g : Plane → ℝ} (hf : LinearGrowth f) (hg : LinearGrowth g) :
    LinearGrowth (fun x => max (f x) (g x)) := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨A + B, by positivity, fun x => ?_⟩
  rw [add_mul]
  exact (norm_max_le _ _).trans (add_le_add (hf x) (hg x))

private theorem affine_convex (l : Plane →L[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ univ (fun x => l x + c) :=
  l.toLinearMap.convexOn convex_univ |>.add_const c

private theorem affineMax_convex (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) :
    ∀ n, ConvexOn ℝ univ (affineMax l c n)
  | 0 => affine_convex _ _
  | n + 1 => (affineMax_convex l c n).sup (affine_convex _ _)

private theorem affineMax_growth (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) :
    ∀ n, LinearGrowth (affineMax l c n)
  | 0 => affine_growth _ _
  | n + 1 => growth_max (affineMax_growth l c n) (affine_growth _ _)

private theorem convex_cont {f : Plane → ℝ} (hf : ConvexOn ℝ univ f) : Continuous f := by
  simpa using hf.continuousOn_interior

theorem OMA.solution : type_of% @OMA.S_mo_478453.main := by
  intro μ ν _ _ hμ hν
  constructor
  · intro h l c n
    exact h _ (affineMax_convex l c n) (affineMax_growth l c n)
  · intro h f hcv hgf
    have hfc := convex_cont hcv
    obtain ⟨l, c, hle, hsup⟩ := hcv.real_univ_sSup_of_nat_affine_eq hfc.lowerSemicontinuous
    have hle' (i : ℕ) (x : Plane) : l i x + c i ≤ f x := hle i x
    have hupper (x : Plane) (n : ℕ) : affineMax l c n x ≤ f x := by
      induction n with
      | zero => exact hle' 0 x
      | succ n ih => exact max_le ih (hle' (n + 1) x)
    have step (x : Plane) (n : ℕ) : affineMax l c n x ≤ affineMax l c (n + 1) x :=
      le_max_left _ _
    have lower (x : Plane) : ∀ n, l n x + c n ≤ affineMax l c n x
      | 0 => le_rfl
      | _ + 1 => le_max_right _ _
    have hlim (x : Plane) : Tendsto (fun n => affineMax l c n x) atTop (𝓝 (f x)) := by
      apply tendsto_atTop_isLUB (monotone_nat_of_le_succ (step x))
      refine ⟨?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact hupper x n
      · intro z hz
        have hpoint : (⨆ i, l i x + c i) = f x := by
          let a : ℕ → Plane → ℝ := fun i y => l i y + c i
          have hbdd : BddAbove (range a) := ⟨f, by
            rintro _ ⟨i, rfl⟩
            exact hle i⟩
          have hbddx (y : Plane) : BddAbove (range fun i => a i y) := ⟨f y, by
            rintro _ ⟨i, rfl⟩
            exact hle' i y⟩
          have ha : (⨆ i, a i) = f := hsup
          change (⨆ i, a i x) = f x
          rw [← ha]
          apply le_antisymm
          · exact ciSup_le fun i => (le_ciSup hbdd i) x
          · have key : (⨆ i, a i) ≤ (fun y => ⨆ i, a i y) :=
              ciSup_le fun i (y : Plane) => le_ciSup (hbddx y) i
            exact key x
        rw [← hpoint]
        exact ciSup_le fun i => (lower x i).trans (hz ⟨i, rfl⟩)
    obtain ⟨A, hA, hA_bound⟩ := affine_growth (l 0) (c 0)
    obtain ⟨B, hB, hB_bound⟩ := hgf
    have conv (m : Measure Plane) [IsProbabilityMeasure m]
        (hm : Integrable (fun x : Plane => ‖x‖) m) :
        Tendsto (fun n => ∫ x, affineMax l c n x ∂m) atTop (𝓝 (∫ x, f x ∂m)) := by
      apply tendsto_integral_of_dominated_convergence
        (fun x : Plane => (A + B) * (1 + ‖x‖))
      · intro n
        exact (convex_cont (affineMax_convex l c n)).aestronglyMeasurable
      · exact ((integrable_const (1 : ℝ)).add hm).const_mul _
      · intro n
        filter_upwards with x
        have hxlo : l 0 x + c 0 ≤ affineMax l c n x :=
          monotone_nat_of_le_succ (step x) (Nat.zero_le n)
        have hxhi := hupper x n
        rw [Real.norm_eq_abs]
        calc
          |affineMax l c n x| ≤ |l 0 x + c 0| + |f x| := by
            rw [abs_le]
            constructor
            · linarith [neg_abs_le (l 0 x + c 0), abs_nonneg (f x)]
            · linarith [le_abs_self (f x), abs_nonneg (l 0 x + c 0)]
          _ ≤ _ := by rw [add_mul]; exact add_le_add (hA_bound x) (hB_bound x)
      · exact Eventually.of_forall hlim
    exact le_of_tendsto_of_tendsto' (conv μ hμ) (conv ν hν) (h l c)
