import OMAStatements.S_mo_484851
import Mathlib

open scoped SchwartzMap FourierTransform BigOperators
open Asymptotics Filter

private def residueEquiv (L : ℕ) (hL : 0 < L) : (Σ _ : Fin L, ℤ) ≃ ℤ where
  toFun p := (p.1 : ℤ) + (L : ℤ) * p.2
  invFun n := ⟨⟨(n % (L : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos n (show (0 : ℤ) < L by exact_mod_cast hL)
    omega⟩, n / (L : ℤ)⟩
  left_inv := by
    rintro ⟨a, k⟩
    have ha : (0 : ℤ) ≤ (a : ℤ) := by positivity
    have hb : (a : ℤ) < (L : ℤ) := by exact_mod_cast a.isLt
    have hn : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
    simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha hb, Int.toNat_natCast,
      Int.add_mul_ediv_left _ _ hn, Int.ediv_eq_zero_of_lt ha hb, zero_add]
  right_inv n := by
    change ((n % (L : ℤ)).toNat : ℤ) + (L : ℤ) * (n / (L : ℤ)) = n
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hL.ne'))]
    exact Int.emod_add_mul_ediv _ _

private theorem summableSchwartzShift (f : 𝓢(ℝ, ℂ)) (s : ℝ) :
    Summable fun k : ℤ => ‖f (s + k)‖ := by
  let fs := SchwartzMap.compSubConstCLM ℂ (-s) f
  have hfs (k : ℤ) : fs k = f (s + k) := by
    change f ((k : ℝ) - -s) = _
    rw [sub_neg_eq_add, add_comm]
  refine Summable.congr (summable_of_isBigO
    (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    (((fs.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite).norm_left)) ?_
  intro k
  exact congrArg norm (hfs k)

private theorem sumAlongResidues {L : ℕ} (e : (Σ _ : Fin L, ℤ) ≃ ℤ)
    (summand : ℤ → ℂ)
    (hnorm : ∀ a : Fin L, Summable fun k : ℤ => ‖summand (e ⟨a, k⟩)‖) :
    (∑' n : ℤ, summand n) = ∑ a : Fin L, ∑' k : ℤ, summand (e ⟨a, k⟩) := by
  let g (p : Σ _ : Fin L, ℤ) := summand (e p)
  have hg : Summable g :=
    ((summable_sigma_of_nonneg fun p => norm_nonneg (g p)).2
      ⟨hnorm, Summable.of_finite⟩).of_norm
  calc
    _ = ∑' p, g p := (e.tsum_eq summand).symm
    _ = ∑' a : Fin L, ∑' k : ℤ, g ⟨a, k⟩ :=
      Summable.tsum_sigma' (fun a => (hnorm a).of_norm) hg
    _ = _ := tsum_fintype _

private theorem weightedPeriod {L : ℕ} (e : (Σ _ : Fin L, ℤ) ≃ ℤ) (summand : ℤ → ℂ)
    (f : 𝓢(ℝ, ℂ)) (w : Fin L → ℂ)
    (hs : ∀ (a : Fin L) (k : ℤ), summand (e ⟨a, k⟩) =
      w a * f (((a : ℕ) : ℝ) / L + k)) :
    (∑' n, summand n) = ∑ a : Fin L, w a *
      ∑' k : ℤ, 𝓕 f k * fourier k (((((a : ℕ) : ℝ) / L) : ℝ) : UnitAddCircle) := by
  have hnorm (a : Fin L) : Summable fun k : ℤ => ‖summand (e ⟨a, k⟩)‖ := by
    refine Summable.congr ((summableSchwartzShift f (((a : ℕ) : ℝ) / L)).mul_left ‖w a‖) fun k => ?_
    exact (norm_mul _ _).symm.trans (congrArg norm (hs a k)).symm
  refine (sumAlongResidues e summand hnorm).trans (Finset.sum_congr rfl fun a _ => ?_)
  let s : ℝ := ((a : ℕ) : ℝ) / L
  calc
    (∑' k : ℤ, summand (e ⟨a, k⟩)) =
        ∑' k : ℤ, w a * f (s + k) := tsum_congr (hs a)
    _ = w a * ∑' k : ℤ, f (s + k) := tsum_mul_left
    _ = w a * ∑' k : ℤ, 𝓕 f k * fourier k (s : UnitAddCircle) :=
      congrArg (w a * ·) (f.tsum_eq_tsum_fourier s)

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_484851.main := by
  classical
  intro q r hq hr b χ F X hX
  dsimp only
  let L := q * r
  have hL : 0 < L := Nat.mul_pos hq hr
  let c : ℝ := (L : ℝ) / X
  have hc : 0 < c := div_pos (by exact_mod_cast hL) hX
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofHomothety
    (LinearEquiv.smulOfNeZero ℝ ℝ c hc.ne') c hc (fun z => by simp [Real.norm_eq_abs,
      abs_of_pos hc])
  let f : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e F
  have hf (u : ℝ) : f u = F (c * u) := rfl
  let w (a : Fin L) := if (a : ℤ) % (r : ℤ) = b % (r : ℤ)
    then χ ((a : ℕ) : ZMod q) else 0
  let summand (n : ℤ) := if n % (r : ℤ) = b % (r : ℤ)
    then χ (n : ZMod q) * F (n / X) else 0
  have hs (a : Fin L) (k : ℤ) :
      summand (residueEquiv L hL ⟨a, k⟩) =
        w a * f (((a : ℕ) : ℝ) / L + k) := by
    change summand ((a : ℤ) + (L : ℤ) * k) = _
    have hmod : ((a : ℤ) + (L : ℤ) * k) % (r : ℤ) = (a : ℤ) % (r : ℤ) := by
      simp only [L, Nat.cast_mul]
      rw [show (q : ℤ) * r * k = (r : ℤ) * ((q : ℤ) * k) by ring]
      exact Int.add_mul_emod_self_left _ _ _
    have hcast : (((a : ℤ) + (L : ℤ) * k : ℤ) : ZMod q) = (a : ℕ) := by
      simp [L, Int.cast_add, Int.cast_mul]
    have harg : (((a : ℤ) + (L : ℤ) * k : ℤ) : ℝ) / X =
        c * (((a : ℕ) : ℝ) / L + k) := by
      push_cast
      dsimp [c]
      field_simp [show (L : ℝ) ≠ 0 by exact_mod_cast hL.ne', hX.ne']
    simp only [summand, w, hmod, hcast, harg, hf]
    split <;> simp
  change (∑' n, summand n) = _
  rw [weightedPeriod (residueEquiv L hL) summand f w hs]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (a : ℤ) % (r : ℤ) = b % (r : ℤ)
  · have hfun : (f : ℝ → ℂ) = fun u => F (c * u) := funext hf
    simp only [w, if_pos h, SchwartzMap.fourier_coe, hfun, c, L]
  · simp [w, h]
