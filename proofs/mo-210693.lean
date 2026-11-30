import OMAStatements.S_mo_210693

open OMA.S_mo_210693

private lemma cubic_strict_mono : StrictMono (fun t : ℝ => t ^ 3) := by
  intro a b hab
  have hfactor : 0 < a ^ 2 + a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a + b), sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne)]
  dsimp
  nlinarith [mul_pos (sub_pos.mpr hab) hfactor]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210693.main) := by
  classical
  let d : Fin 1 → ℕ := fun _ => 1
  let u : Fin 1 → Profile d → ℝ := fun _ x => -(x 0 0 ^ 4)
  let g : Profile d → Profile d := fun x i j => -(4 * x i j ^ 3)
  have hup (x : Profile d) (i : Fin 1) (t : Strategy d i) :
      u i (Function.update x i t) = -(t 0 ^ 4) := by
    fin_cases i
    simp [u]
  intro H
  obtain ⟨δ, hδ, HB⟩ := H 1 d (fun _ => Set.univ) u g (fun _ => 1) 0
    (by simp)
    (fun x i => by
      simp only [hup]
      have hc := ((Even.strictConvexOn_pow (n := 4) (by decide) (by decide)).neg).concaveOn
      simpa [Function.comp_def] using hc.comp_linearMap
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d i) => ℝ) 0))
    (fun x i j => by
      change Fin 1 at j
      fin_cases j
      simp only [hup, g]
      change HasDerivAt (-(fun t : ℝ => t ^ 4)) (-(4 * x i 0 ^ 3)) (x i 0)
      have hd := (hasDerivAt_pow 4 (x i 0)).neg
      norm_num at hd
      exact hd)
    (by
      intro x y _ _ hxy
      have h0 : x 0 0 ≠ y 0 0 := fun he => hxy (by
        funext i j
        fin_cases i
        change Fin 1 at j
        fin_cases j
        exact he)
      rcases lt_or_gt_of_ne h0 with hlt | hlt
      · have hp := cubic_strict_mono hlt
        simp only [d, Fin.sum_univ_one, one_mul, g]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (by linarith)
      · have hp := cubic_strict_mono hlt
        simp only [d, Fin.sum_univ_one, one_mul, g]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (by linarith))
    (by
      refine ⟨by simp, ?_⟩
      intro i t _
      rw [hup]
      change -(t 0 ^ 4) ≤ -(0 : ℝ) ^ 4
      nlinarith [sq_nonneg (t 0 ^ 2)])
    (by
      intro x hx
      have h := hx.2 0 0 (Set.mem_univ _)
      simp only [hup, Pi.zero_apply, zero_pow (by decide : (4 : ℕ) ≠ 0), neg_zero, u] at h
      have h0 : x 0 0 = 0 := by
        by_contra hn
        have := pow_pos (abs_pos.mpr hn) 4
        rw [Even.pow_abs (by decide : Even (4 : ℕ))] at this
        linarith
      funext i j
      fin_cases i
      change Fin 1 at j
      fin_cases j
      exact h0)
  let a : ℝ := max 1 δ⁻¹
  have ha : 1 ≤ a := le_max_left _ _
  have haδ : 1 ≤ δ * a := by
    calc
      1 = δ * δ⁻¹ := (mul_inv_cancel₀ hδ.ne').symm
      _ ≤ δ * a := mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  let z : ℕ → ℝ := Nat.rec a (fun _ t => t - δ * (4 * t ^ 3))
  have grow (t : ℝ) (ht : a ≤ |t|) : |t| + 1 ≤ |t - δ * (4 * t ^ 3)| := by
    have h₁ : 1 ≤ |t| := ha.trans ht
    have h₂ : 1 ≤ δ * |t| :=
      haδ.trans (mul_le_mul_of_nonneg_left ht hδ.le)
    have h₃ : 1 ≤ δ * t ^ 2 := by
      have hmul := mul_le_mul h₂ h₁ (by norm_num : (0 : ℝ) ≤ 1)
        (mul_nonneg hδ.le (abs_nonneg t))
      calc
        1 = 1 * 1 := by ring
        _ ≤ δ * |t| * |t| := hmul
        _ = δ * t ^ 2 := by rw [mul_assoc, abs_mul_abs_self, pow_two]
    rw [show t - δ * (4 * t ^ 3) = t * (1 - 4 * (δ * t ^ 2)) by ring, abs_mul,
      abs_of_nonpos (show 1 - 4 * (δ * t ^ 2) ≤ 0 by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ δ * t ^ 2 - 1 by linarith)]
  have hz (k : ℕ) : a + (k : ℝ) ≤ |z k| := by
    induction k with
    | zero => simp [z, abs_of_nonneg (by linarith : 0 ≤ a)]
    | succ k ih =>
      have h := grow (z k) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      change a + ((k + 1 : ℕ) : ℝ) ≤ |z k - δ * (4 * z k ^ 3)|
      push_cast
      linarith
  obtain ⟨C, N, hN⟩ := HB δ hδ le_rfl (fun k _ _ => z k) (by simp)
    (by intro k i j; change z k - δ * (4 * z k ^ 3) = _; simp [g, sub_eq_add_neg])
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hb := hN (max N m) (le_max_left _ _)
  let q : Profile d := fun _ _ => z (max N m)
  have hn := (norm_le_pi_norm (q 0) 0).trans (norm_le_pi_norm q 0)
  simp only [sub_zero] at hb
  have hnorm : |z (max N m)| ≤ C := by
    simpa only [q, Real.norm_eq_abs] using hn.trans hb
  have hnm : (m : ℝ) ≤ (max N m : ℕ) := by exact_mod_cast le_max_right N m
  linarith [hz (max N m)]
