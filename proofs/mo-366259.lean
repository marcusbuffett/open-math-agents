import OMAStatements.S_mo_366259

open OMA.S_mo_366259
open scoped BigOperators

open Set

private theorem derivative_sign {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (h : ∀ x, 1 ≤ deriv u x ^ 2) :
    (∀ x, 1 ≤ deriv u x) ∨ (∀ x, deriv u x ≤ -1) := by
  have hc : Continuous (deriv u) := (hu.deriv' (n := 2)).continuous
  have hn : ∀ x, deriv u x ≠ 0 := fun x hx => by have hh := h x; rw [hx] at hh; norm_num at hh
  have hsign : ∀ x, deriv u x ≤ -1 ∨ 1 ≤ deriv u x := by
    intro x
    by_contra! hx
    nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2), h x]
  rcases hsign 0 with hneg | hpos
  · right
    intro x
    rcases hsign x with hx | hx
    · exact hx
    · have hi : IsPreconnected (range (deriv u)) := isPreconnected_range hc
      rcases hi.ordConnected.out (mem_range_self (0 : ℝ)) (mem_range_self x)
        (show 0 ∈ Icc (deriv u 0) (deriv u x) from ⟨by linarith, by linarith⟩) with ⟨y, hy⟩
      exact (hn y hy).elim
  · left
    intro x
    rcases hsign x with hx | hx
    · have hi : IsPreconnected (range (deriv u)) := isPreconnected_range hc
      rcases hi.ordConnected.out (mem_range_self x) (mem_range_self (0 : ℝ))
        (show 0 ∈ Icc (deriv u x) (deriv u 0) from ⟨by linarith, by linarith⟩) with ⟨y, hy⟩
      exact (hn y hy).elim
    · exact hx

theorem OMA.solution : type_of% @OMA.S_mo_366259.main := by
  constructor
  · refine ⟨fun x => Real.exp (x ^ 2), by fun_prop, ?_⟩
    rintro ⟨u, hu, heq⟩
    have hd := hu.differentiable (by decide : (3 : WithTop ℕ∞) ≠ 0)
    have hp : ∃ x, 0 < u x := by
      by_contra! hn
      have hb (x : ℝ) : 1 ≤ deriv u x ^ 2 := by
        linarith [heq x, mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (x ^ 2)).le (hn x)]
      rcases derivative_sign hu hb with h | h
      · have hm : Monotone (fun x => u x - x) := by
          apply monotone_of_deriv_nonneg (hd.sub differentiable_id)
          intro x
          rw [((hd x).hasDerivAt.sub (hasDerivAt_id x)).deriv]
          linarith [h x]
        have hcomp := hm (show (0 : ℝ) ≤ 1 - u 0 by linarith [hn 0])
        dsimp at hcomp
        linarith [hn (1 - u 0)]
      · have hm : Monotone (fun x => -u x - x) := by
          apply monotone_of_deriv_nonneg (hd.neg.sub differentiable_id)
          intro x
          rw [((hd x).hasDerivAt.neg.sub (hasDerivAt_id x)).deriv]
          linarith [h x]
        have hcomp := hm (show (u 0 - 1 : ℝ) ≤ 0 by linarith [hn 0])
        dsimp at hcomp
        linarith [hn (u 0 - 1)]
    obtain ⟨a, ha⟩ := hp
    let B := |a| + 2 + 1 / u a
    have hB : 1 < B := by dsimp [B]; linarith [abs_nonneg a, div_pos zero_lt_one ha]
    have haB : a ∈ Icc (-B) B := by
      have aux : |a| ≤ B := by dsimp [B]; linarith [div_pos zero_lt_one ha]
      exact abs_le.mp aux
    obtain ⟨m, -, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨a, haB⟩ hu.continuous.continuousOn
    have hmglobal : IsMaxOn u univ m := by
      intro x _
      by_cases hx : x ∈ Icc (-B) B
      · exact hm hx
      · have habs : B < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
        have huaux : u x ≤ u a := by
          by_contra! hlt
          have hexp : 1 + x ^ 2 ≤ Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
          have hsq : |x| ≤ x ^ 2 := by
            rw [← sq_abs]
            nlinarith [mul_nonneg (show 0 ≤ |x| by positivity)
              (show 0 ≤ |x| - 1 by linarith)]
          have hdiv : 1 / u a < |x| := by
            dsimp [B] at habs
            linarith [abs_nonneg a]
          have hmul : 1 < |x| * u a := (div_lt_iff₀ ha).mp hdiv
          have hmul' := mul_lt_mul_of_pos_right hlt (Real.exp_pos (x ^ 2))
          have hc := mul_le_mul_of_nonneg_right (show |x| ≤ Real.exp (x ^ 2) by linarith) ha.le
          nlinarith [heq x, sq_nonneg (deriv u x)]
        exact huaux.trans (hm haB)
    have hdu : deriv u m = 0 := (hmglobal.isLocalMax (by simp)).deriv_eq_zero
    have hum : 0 < u m := ha.trans_le (hm haB)
    have d1 := hu.deriv' (n := 2)
    have d2 := d1.deriv' (n := 1)
    have heq' (x : ℝ) :
        2 * deriv u x * deriv (deriv u) x +
          (Real.exp (x ^ 2) * (2 * x)) * u x +
          Real.exp (x ^ 2) * deriv u x = 0 := by
      have hx := ((hasDerivAt_id x).pow 2).exp
      have h := (((d1.differentiable (by simp) x).hasDerivAt.pow 2).add
        (hx.mul (hd x).hasDerivAt)).deriv
      have ht : (fun x => deriv u x ^ 2 + Real.exp (x ^ 2) * u x) = fun _ => 1 :=
        funext heq
      change deriv (fun t => deriv u t ^ 2 + Real.exp (t ^ 2) * u t) x = _ at h
      rw [ht, deriv_const] at h
      simp only [Nat.reduceSub, pow_one, id, Nat.cast_ofNat, Pi.pow_apply] at h
      linear_combination -h
    have hm0 : m = 0 := by
      specialize heq' m
      rw [hdu] at heq'
      have hmprod : Real.exp (m ^ 2) * (2 * m) * u m = 0 := by linarith
      rcases mul_eq_zero.mp hmprod with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact ((Real.exp_pos _).ne' h).elim
        · linarith
      · exact (hum.ne' h).elim
    subst m
    have hu0 : u 0 = 1 := by simpa [hdu] using heq 0
    have ddu := (d1.differentiable (by simp) 0).hasDerivAt
    have ddd := (d2.differentiable (by simp) 0).hasDerivAt
    have du := (hd 0).hasDerivAt
    have de : HasDerivAt (fun x : ℝ => Real.exp (x ^ 2)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).exp
    have dl := (((ddu.const_mul 2).mul ddd).add
      ((de.mul ((hasDerivAt_id (0 : ℝ)).const_mul 2)).mul du)).add (de.mul ddu)
    have ht : (fun x => 2 * deriv u x * deriv (deriv u) x +
        (Real.exp (x ^ 2) * (2 * x)) * u x +
        Real.exp (x ^ 2) * deriv u x) = fun _ => 0 := funext heq'
    have h := dl.deriv
    change deriv (fun t => 2 * deriv u t * deriv (deriv u) t +
      Real.exp (t ^ 2) * (2 * t) * u t + Real.exp (t ^ 2) * deriv u t) 0 = _ at h
    rw [ht, deriv_const] at h
    simp [hdu, hu0] at h
    nlinarith [sq_nonneg (4 * deriv (deriv u) 0 + 1)]
  · rintro ⟨u, hu, hp, he⟩
    rcases derivative_sign hu (fun x => (he x).ge) with h | h
    · have hm : StrictMono u := strictMono_of_deriv_pos fun x => by linarith [h x]
      have hi := hm (show (0 : ℝ) < 1 by norm_num)
      have hEq : u 1 = u 0 := by simpa only [zero_add] using hp 0
      exact (by rw [hEq] at hi; exact (lt_irrefl _ hi).elim)
    · have hm : StrictAnti u := strictAnti_of_deriv_neg fun x => by linarith [h x]
      have hi := hm (show (0 : ℝ) < 1 by norm_num)
      have hEq : u 1 = u 0 := by simpa only [zero_add] using hp 0
      exact (by rw [hEq] at hi; exact (lt_irrefl _ hi).elim)
