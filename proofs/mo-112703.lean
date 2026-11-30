import OMAStatements.S_mo_112703

open OMA.S_mo_112703
open scoped BigOperators

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_112703.main := by
  intro N target w δ hN htarget hw hw1 hδ hδ1
  let l := Real.log (1 / δ)
  let C := (N : ℝ) * l + 1
  let g := target / w - target
  let t := Real.log (C / δ) / g
  let b := (N : ℝ) * l * Real.exp (target * t)
  let m := ⌈b⌉₊
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < l := Real.log_pos ((lt_div_iff₀ hδ).2 (by simpa using hδ1))
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  have hg : 0 < g := by
    dsimp [g]
    apply sub_pos.mpr ((lt_div_iff₀ hw).2 ?_)
    nlinarith
  have hratio : 1 < C / δ := (lt_div_iff₀ hδ).2 (by linarith)
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hratio.le) hg.le
  have hm₁ : b ≤ (m : ℝ) := Nat.le_ceil b
  have hm₂ : (m : ℝ) ≤ b + 1 := (Nat.ceil_lt_add_one (by dsimp [b]; positivity)).le
  have hdecay : Real.exp (-g * t) = δ / C := by
    rw [show -g * t = -Real.log (C / δ) by dsimp [t]; field_simp [hg.ne'],
      Real.exp_neg, Real.exp_log (by linarith : 0 < C / δ), inv_div]
  change 0 ≤ t ∧ _
  refine ⟨ht, ?_⟩
  intro rates hr Ω _ μ _ X hX hi htail
  let p := mixtureTail N rates t
  change ∀ j : Fin m, μ.real (X j ⁻¹' Ioi t) = p at htail
  have hp : 0 ≤ p := by dsimp [p, mixtureTail]; positivity
  have hupper (ha : ∀ j, rates j ≠ target) :
      p ≤ Real.exp (-(target / w) * t) := by
    apply (div_le_iff₀ hNr).2
    calc
      _ ≤ ∑ _j : Fin N, Real.exp (-(target / w) * t) := by
        apply Finset.sum_le_sum
        intro j _
        exact Real.exp_le_exp.mpr (by
          have h := (hr j).resolve_left (ha j)
          nlinarith)
      _ = _ := by simp [mul_comm]
  constructor
  · intro ha
    calc
      _ ≤ ∑ j, μ.real (X j ⁻¹' Ioi t) := measureReal_iUnion_fintype_le _
      _ = (m : ℝ) * p := by
        simp only [htail, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
      _ ≤ (b + 1) * Real.exp (-(target / w) * t) :=
        mul_le_mul hm₂ (hupper ha) hp (by positivity)
      _ ≤ (C * Real.exp (target * t)) * Real.exp (-(target / w) * t) := by
        gcongr
        have hex : 1 ≤ Real.exp (target * t) := Real.one_le_exp (by positivity)
        dsimp [b, C]
        nlinarith
      _ = δ := by
        rw [mul_assoc, ← Real.exp_add,
          show target * t + -(target / w) * t = -g * t by dsimp [g]; ring, hdecay]
        field_simp [show C ≠ 0 by linarith]
  · rintro ⟨j, hj⟩
    let a := Real.exp (-target * t) / N
    have ha : a ≤ p := by
      apply (div_le_div_iff_of_pos_right hNr).2
      rw [← hj]
      exact Finset.single_le_sum (f := fun i => Real.exp (-(rates i) * t))
        (fun i _ => Real.exp_nonneg _) (Finset.mem_univ j)
    have hc (i : Fin m) : μ.real (X i ⁻¹' Iic t) = 1 - p := by
      rw [← compl_Ioi, preimage_compl, measureReal_compl ((hX i) measurableSet_Ioi),
        probReal_univ, htail i]
    have hm : μ (⋂ i : Fin m, X i ⁻¹' Iic t) = ∏ i : Fin m, μ (X i ⁻¹' Iic t) := by
      simpa using hi.measure_inter_preimage_eq_mul Finset.univ
        (sets := fun _ : Fin m => Iic t) (fun _ _ => measurableSet_Iic)
    have hmr : μ.real (⋂ i : Fin m, X i ⁻¹' Iic t) = (1 - p) ^ m := by
      simp only [measureReal_def, hm, ENNReal.toReal_prod]
      change (∏ i : Fin m, μ.real (X i ⁻¹' Iic t)) = _
      simp [hc]
    have hma : l ≤ (m : ℝ) * a := by
      have hp := mul_le_mul_of_nonneg_right hm₁ (show 0 ≤ a by dsimp [a]; positivity)
      have he : b * a = l := by
        dsimp [b, a]
        rw [show -target * t = -(target * t) by ring, Real.exp_neg]
        field_simp [hNr.ne', Real.exp_ne_zero]
      rwa [he] at hp
    rw [hmr]
    have hbase : 0 ≤ 1 - p := by
      have : 0 < m := Nat.ceil_pos.mpr (by dsimp [b]; positivity)
      rw [← hc ⟨0, this⟩]
      exact measureReal_nonneg
    calc
      (1 - p) ^ m ≤ Real.exp (-a) ^ m := by
        gcongr
        linarith [Real.add_one_le_exp (-a)]
      _ = Real.exp (-(m : ℝ) * a) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-l) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := by dsimp [l]; rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
