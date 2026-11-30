import OMAStatements.S_mo_397823

open scoped BigOperators
open OMA.S_mo_397823

theorem OMA.solution : type_of% @OMA.S_mo_397823.main := by
  intro N hN e x hx₀ hx₁
  let I := Fin (2 * N + 1)
  let a := coordinate N
  let d := fun i => a i - x
  let w (t : ℝ) (i : I) := Real.exp (e i + t * d i)
  let r (t : ℝ) (i : I) := d i * w t i
  let F (t : ℝ) := ∑ i, r t i
  let l : I := 0
  let u : I := Fin.last (2 * N)
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hl : a l = -1 := by
    dsimp [a, l, coordinate, I]
    rw [Nat.cast_zero, zero_sub, neg_div, div_self hN']
  have hu : a u = 1 := by
    dsimp [a, u, coordinate, I]
    push_cast
    rw [show 2 * (N : ℝ) - N = N by ring, div_self hN']
  have hdl : d l < 0 := sub_neg.mpr (hl ▸ hx₀)
  have hdu : 0 < d u := sub_pos.mpr (hu ▸ hx₁)
  have hm (i : I) : Monotone (fun t => r t i) := by
    intro s t hst
    rcases le_or_gt 0 (d i) with hd | hd
    · exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_right hst hd) _)) hd
    · exact mul_le_mul_of_nonpos_left
        (Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonpos_right hst hd.le) _)) hd.le
  have hw (t : ℝ) (i : I) : Real.exp (e i) * (1 + t * d i) ≤ w t i := by
    rw [show w t i = Real.exp (e i) * Real.exp (t * d i) by exact Real.exp_add _ _]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _ |>.trans_eq' (add_comm _ _))
      (Real.exp_pos _).le
  let c (i : I) := (d i)^2 * Real.exp (e i)
  have hcl : 0 < c l := mul_pos (sq_pos_of_ne_zero hdl.ne) (Real.exp_pos _)
  have hcu : 0 < c u := mul_pos (sq_pos_of_ne_zero hdu.ne') (Real.exp_pos _)
  have hupper (t : ℝ) (ht : 0 ≤ t) : F 0 + c u * t ≤ F t := by
    have hsum : (∑ i ∈ Finset.univ.erase u, r 0 i) ≤ ∑ i ∈ Finset.univ.erase u, r t i :=
      Finset.sum_le_sum fun i _ => hm i ht
    have hterm : r 0 u + c u * t ≤ r t u := by
      have hh := mul_le_mul_of_nonneg_left (hw t u) hdu.le
      simp only [r, w, zero_mul, add_zero, c]
      linarith only [hh]
    simpa only [F, ← add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ u)] using
      add_le_add hsum hterm
  have hlower (t : ℝ) (ht : t ≤ 0) : F t ≤ F 0 + c l * t := by
    have hsum : (∑ i ∈ Finset.univ.erase l, r t i) ≤ ∑ i ∈ Finset.univ.erase l, r 0 i :=
      Finset.sum_le_sum fun i _ => hm i ht
    have hterm : r t l ≤ r 0 l + c l * t := by
      have hh := mul_le_mul_of_nonpos_left (hw t l) hdl.le
      simp only [r, w, zero_mul, add_zero, c]
      linarith only [hh]
    simpa only [F, ← add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ l)] using
      add_le_add hsum hterm
  let A := -(‖F 0‖ + 1) / c l
  let B := (‖F 0‖ + 1) / c u
  have ha : A ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [norm_nonneg (F 0)]) hcl.le
  have hb : 0 ≤ B := div_nonneg (by positivity) hcu.le
  have hA : F A ≤ 0 := (hlower A ha).trans (by
    dsimp [A]
    rw [mul_comm, div_mul_cancel₀ _ hcl.ne']
    linarith [le_abs_self (F 0), Real.norm_eq_abs (F 0)])
  have hB : 0 ≤ F B := le_trans (by
    dsimp [B]
    rw [mul_comm, div_mul_cancel₀ _ hcu.ne']
    linarith [neg_abs_le (F 0), Real.norm_eq_abs (F 0)]) (hupper B hb)
  have hcont : Continuous F := by
    unfold F r w
    fun_prop
  obtain ⟨t, ht⟩ := intermediate_value_univ A B hcont (show 0 ∈ Set.Icc (F A) (F B) from ⟨hA, hB⟩)
  let Z := ∑ i, w t i
  let p := fun i => w t i / Z
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨l, Finset.mem_univ _⟩
  have hp (i : I) : 0 < p i := div_pos (Real.exp_pos _) hZ
  have hp₁ : ∑ i, p i = 1 := by
    change ∑ i, w t i / Z = 1
    rw [← Finset.sum_div, div_self hZ.ne']
  have hd₀ : ∑ i, d i * p i = 0 := by
    simp only [p, ← mul_div_assoc, ← Finset.sum_div]
    change F t / Z = 0
    rw [ht, zero_div]
  have hp₂ : ∑ i, a i * p i = x := by
    simp only [d, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hd₀
    rw [hp₁, mul_one] at hd₀
    exact sub_eq_zero.mp hd₀
  have he (i : I) : e i - Real.log (p i) = Real.log Z - t * d i := by
    dsimp [p, w]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  have hsum (q : I → ℝ) (hq₁ : ∑ i, q i = 1) (hq₂ : ∑ i, a i * q i = x) :
      ∑ i, (e i - Real.log (p i)) * q i = Real.log Z := by
    simp only [he, d, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hq₂]
    rw [hq₁, mul_one, mul_one, sub_self, mul_zero, sub_zero]
  refine ⟨t, ht, hp, hp₁, hp₂, ?_⟩
  intro q hq hq₁ hq₂
  have hle (i : I) : (e i - Real.log (q i)) * q i ≤
      (e i - Real.log (p i)) * q i + p i - q i := by
    rcases eq_or_lt_of_le (hq i) with hz | hqi
    · simpa [← hz] using (hp i).le
    have hlog := mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (div_pos (hp i) hqi)) hqi.le
    rw [Real.log_div (hp i).ne' hqi.ne'] at hlog
    simp only [sub_mul, div_mul_cancel₀ _ hqi.ne', one_mul] at hlog
    linarith only [hlog]
  calc
    objective e q ≤ ∑ i, ((e i - Real.log (p i)) * q i + p i - q i) :=
      Finset.sum_le_sum (fun i _ => hle i)
    _ = objective e p := by
      simp only [objective, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum q hq₁ hq₂,
        hsum p hp₁ hp₂, hq₁]
      rw [hp₁, add_sub_cancel_right]
