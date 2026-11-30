import OMAStatements.S_mo_344844

open OMA.S_mo_344844
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_344844.main := by
  intro R _ A₀ π hπ hex hsep
  classical
  let H (x : R) (k : ℤ) := (↑(π ^ k) : R) * x ∈ A₀
  have hmon (x : R) : Monotone (H x) := by
    intro a b hab ha
    have heq : b = (↑(b - a).toNat : ℤ) + a := by omega
    have hm : (↑(π ^ (b - a).toNat) : R) ∈ A₀ := by
      simpa using A₀.pow_mem hπ (b - a).toNat
    dsimp [H] at ha ⊢
    rw [heq, zpow_add, zpow_natCast, Units.val_mul, mul_assoc]
    exact A₀.mul_mem hm ha
  have hcut (x : R) (hx : x ≠ 0) : ∃ a : ℤ, H x a ∧ ∀ b, H x b → a ≤ b := by
    apply Int.exists_least_of_bdd
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬H x (-(n : ℤ)) := by
        by_contra! hc
        exact hx (hsep x hc)
      exact ⟨-(n : ℤ), fun z hz ↦ by
        by_contra! h
        exact hn (hmon x h.le hz)⟩
    · obtain ⟨n, hn⟩ := hex x
      exact ⟨n, hn⟩
  let c (x : R) : ℤ := if hx : x = 0 then 0 else (hcut x hx).choose
  have hcm (x : R) : H x (c x) := by
    by_cases hx : x = 0
    · simp [H, hx]
    · simpa only [c, dif_neg hx] using (hcut x hx).choose_spec.1
  have hcl {x : R} (hx : x ≠ 0) {k : ℤ} (hk : H x k) : c x ≤ k := by
    simpa only [c, dif_neg hx] using (hcut x hx).choose_spec.2 k hk
  let g (x : R) : ℝ := if x = 0 then 0 else Real.exp (c x : ℝ)
  have hg0 (x : R) : 0 ≤ g x := by unfold g; split <;> positivity
  have hg {x : R} {k : ℤ} (hk : H x k) : g x ≤ Real.exp (k : ℝ) := by
    by_cases hx : x = 0
    · simp [g, hx, (Real.exp_pos (k : ℝ)).le]
    · simp only [g, if_neg hx, Real.exp_le_exp]
      exact_mod_cast hcl hx hk
  have hgadd (x y : R) : g (x + y) ≤ max (g x) (g y) := by
    by_cases hx : x = 0
    · simpa [hx, g] using le_max_right (0 : ℝ) (g y)
    by_cases hy : y = 0
    · simpa [hy, g] using le_max_left (g x) (0 : ℝ)
    let k := max (c x) (c y)
    have h : H (x + y) k := by
      dsimp [H]
      rw [mul_add]
      exact A₀.add_mem (hmon x (le_max_left _ _) (hcm x))
        (hmon y (le_max_right _ _) (hcm y))
    calc
      g (x + y) ≤ Real.exp (k : ℝ) := hg h
      _ = max (g x) (g y) := by
        simp only [g, if_neg hx, if_neg hy, k, Int.cast_max, Real.exp_monotone.map_max]
  have hgneg (x : R) : g (-x) = g x := by
    by_cases hx : x = 0
    · simp [hx]
    have hneg {y : R} {k : ℤ} : H (-y) k ↔ H y k := by simp [H]
    have hc : c (-x) = c x :=
      le_antisymm (hcl (neg_ne_zero.mpr hx) (hneg.mpr (hcm x))) (hcl hx (hneg.mp (hcm (-x))))
    simp [g, hx, hc]
  have hgmul (x y : R) : g (x * y) ≤ g x * g y := by
    by_cases hx : x = 0
    · simp [g, hx]
    by_cases hy : y = 0
    · simp [g, hy]
    have h : H (x * y) (c x + c y) := by
      have hp := A₀.mul_mem (hcm x) (hcm y)
      simpa only [H, zpow_add, Units.val_mul, mul_mul_mul_comm] using hp
    calc
      g (x * y) ≤ Real.exp ((c x + c y : ℤ) : ℝ) := hg h
      _ = g x * g y := by simp [g, hx, hy, Real.exp_add]
  let μ : RingSeminorm R :=
    { toFun := g
      map_zero' := by simp [g]
      add_le' := fun x y ↦ (hgadd x y).trans (max_le (by linarith [hg0 y]) (by linarith [hg0 x]))
      neg' := hgneg
      mul_le' := hgmul }
  have hna : IsNonarchimedean μ := hgadd
  have hμ1 : μ 1 ≤ 1 := by
    change g 1 ≤ 1
    simpa using hg (x := (1 : R)) (k := 0) (by simp [H])
  let U (x : R) := {r : ℝ | ∃ (m : ℕ+) (k : ℤ),
    H (x ^ (m : ℕ)) k ∧ r = Real.exp ((k : ℝ) / (m : ℝ))}
  have hρ (x : R) : sInf (U x) = smoothingFun μ x := by
    have hnon : (U x).Nonempty := by
      obtain ⟨k, hk⟩ := hex (x ^ ((1 : ℕ+) : ℕ))
      exact ⟨_, 1, k, hk, rfl⟩
    have hlo : BddBelow (U x) := ⟨0, by rintro _ ⟨m, k, _, rfl⟩; positivity⟩
    have hmem (m : ℕ+) (k : ℤ) (hk : H (x ^ (m : ℕ)) k) :
        sInf (U x) ≤ Real.exp ((k : ℝ) / (m : ℝ)) :=
      csInf_le hlo ⟨m, k, hk, rfl⟩
    have hroot (m : ℕ+) (k : ℤ) :
        Real.exp (k : ℝ) ^ (1 / (m : ℝ)) = Real.exp ((k : ℝ) / (m : ℝ)) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    apply le_antisymm
    · apply le_ciInf
      intro m
      change sInf (U x) ≤ g (x ^ (m : ℕ)) ^ (1 / (m : ℝ))
      by_cases hm : x ^ (m : ℕ) = 0
      · have hm' : 0 < (m : ℝ) := by exact_mod_cast m.pos
        simp only [g, hm, if_pos rfl, Real.zero_rpow (one_div_ne_zero hm'.ne')]
        by_contra! hs
        obtain ⟨k, hk⟩ := exists_int_lt (Real.log (sInf (U x)) * (m : ℝ))
        have hk' : (k : ℝ) / (m : ℝ) < Real.log (sInf (U x)) := (div_lt_iff₀ hm').mpr hk
        exact (not_lt_of_ge (hmem m k (by simp [H, hm])))
          (by simpa only [Real.exp_log hs] using Real.exp_lt_exp.mpr hk')
      · dsimp [g]
        rw [if_neg hm, hroot]
        exact hmem m _ (hcm _)
    · apply le_csInf hnon
      rintro _ ⟨m, k, hk, rfl⟩
      refine (ciInf_le (smoothingSeminormSeq_bddBelow μ x) m).trans ?_
      rw [← hroot]
      exact Real.rpow_le_rpow (hg0 _) (hg hk) (by positivity)
  constructor
  · intro x y
    change sInf (U (x + y)) ≤ max (sInf (U x)) (sInf (U y))
    simp only [hρ]
    exact isNonarchimedean_smoothingFun μ hμ1 hna x y
  · rintro ⟨x, hx, m, hm⟩ ⟨B, ⟨N, hN⟩, hB⟩
    apply hx
    apply hsep x
    intro n
    let a : R := (↑(π ^ (-(N : ℤ) - (n : ℤ))) : R) * x
    have hmpos : 0 < m := by
      by_contra! h
      have hz : m = 0 := by omega
      have h10 : (1 : R) = 0 := by simpa [hz] using hm
      exact hx (by simpa using congrArg (· * x) h10)
    have ham : a ^ m ∈ B := by simp [a, mul_pow, hm]
    have ha := hN a (hB a m hmpos ham)
    dsimp [a] at ha
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add,
      show (N : ℤ) + (-(N : ℤ) - (n : ℤ)) = -(n : ℤ) by omega] at ha
    exact ha
