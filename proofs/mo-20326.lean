import OMAStatements.S_mo_20326
import Mathlib

open Filter
open scoped Topology
open OMA.S_mo_20326

private theorem exponentBound (m n : ℕ) : m + n + 2 ≤ (m + 2) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, pow_succ]
    have hpos : 1 ≤ (m + 2) ^ (n + 1) := Nat.succ_le_of_lt (pow_pos (by omega) _)
    nlinarith

private theorem geometricProduct {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < 1) :
    Summable (fun p : ℕ × ℕ => r ^ p.1 * r ^ p.2) := by
  have hg := summable_geometric_of_lt_one h₀ h₁
  apply (summable_prod_of_nonneg (fun p => mul_nonneg (pow_nonneg h₀ p.1)
    (pow_nonneg h₀ p.2))).mpr
  refine ⟨fun m => hg.mul_left (r ^ m), ?_⟩
  simp_rw [tsum_mul_left]
  exact hg.mul_right _

private theorem absoluteInterior {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ => ‖term q (p.1 + 2) (p.2 + 1)‖) :=
  (geometricProduct (norm_nonneg q) hq).of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
    rw [term, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← pow_add]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_trans (by omega) (exponentBound p.1 p.2)))

theorem OMA.solution : type_of% @OMA.S_mo_20326.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨absoluteInterior hq, ?_⟩
    have hs : Summable (Function.uncurry fun m n : ℕ => term q (m + 2) (n + 1)) :=
      Summable.of_norm (absoluteInterior hq)
    exact hs.tsum_comm.symm
  · intro q
    have heq : (fun r : ℝ => ∑' n : ℕ, (-1 : ℂ) ^ n * q * (r : ℂ) ^ n)
        =ᶠ[𝓝[<] 1] (fun r : ℝ => q / (1 + (r : ℂ))) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds (show (-1 : ℝ) < 1 by norm_num))] with r hr hr'
      have h : ‖-(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, abs_lt] using And.intro hr' (show r < 1 from hr)
      calc
        (∑' n : ℕ, (-1 : ℂ) ^ n * q * (r : ℂ) ^ n) =
            ∑' n : ℕ, q * (-(r : ℂ)) ^ n := by
              congr 1
              funext n
              rw [neg_eq_neg_one_mul, mul_pow]
              ring
        _ = _ := by rw [tsum_mul_left, tsum_geometric_of_norm_lt_one h]; simp [div_eq_mul_inv]
    apply Filter.Tendsto.congr' heq.symm
    have hc : ContinuousAt (fun r : ℝ => q / (1 + (r : ℂ))) 1 :=
      continuousAt_const.div (by fun_prop) (by norm_num)
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    norm_num at ht ⊢
    exact ht
  · have h (m n : ℕ) : term 0 (m + 2) (n + 1) = 0 := by
      rw [term, zero_pow (pow_ne_zero _ (by omega)), mul_zero]
    simp [abelValue, h]
  · let interior : ℂ → ℂ := fun q =>
      ∑' p : ℕ × ℕ, term q (p.1 + 2) (p.2 + 1)
    let W : ℕ × ℕ → ℝ := fun p => (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2
    have hW : Summable W := geometricProduct (by norm_num) (by norm_num)
    have hlim : Tendsto interior (𝓝 0) (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun q : ℂ => ‖q‖ ^ 2 * ∑' p, W p)
      · have hc : ContinuousAt (fun q : ℂ => ‖q‖ ^ 2 * ∑' p, W p) 0 := by fun_prop
        simpa using hc.tendsto
      · exact Eventually.of_forall fun _ => norm_nonneg _
      · filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
          (show ‖(0 : ℂ)‖ < (1 / 2 : ℝ) by norm_num)] with q hq
        rw [← tsum_mul_left]
        apply tsum_of_norm_bounded (hW.mul_left (‖q‖ ^ 2)).hasSum
        intro p
        rw [term, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        calc
          ‖q‖ ^ ((p.1 + 2) ^ (p.2 + 1)) ≤ ‖q‖ ^ (p.1 + p.2 + 2) :=
            pow_le_pow_of_le_one (norm_nonneg q) (by linarith) (exponentBound p.1 p.2)
          _ ≤ ‖q‖ ^ 2 * W p := by
            rw [pow_add, pow_add]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg q) hq.le _)
                (pow_le_pow_left₀ (norm_nonneg q) hq.le _)
                (pow_nonneg (norm_nonneg q) _) (by positivity)) (pow_nonneg (norm_nonneg q) _)
              |>.trans_eq (mul_comm _ _)
    have heq : abelValue =ᶠ[𝓝 0] (fun q : ℂ => q / 2 + interior q) := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
        (show ‖(0 : ℂ)‖ < 1 by norm_num)] with q hq
      exact congrArg ((q / 2) + ·) (Summable.of_norm (absoluteInterior hq)).tsum_prod.symm
    exact (by simpa using ((continuous_id.continuousAt.div_const (2 : ℂ)).tendsto.add hlim) :
      Tendsto (fun q : ℂ => q / 2 + interior q) (𝓝 0) (𝓝 0)).congr' heq.symm
