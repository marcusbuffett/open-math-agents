import OMAStatements.S_mo_470949

open OMA.S_mo_470949
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_470949.main := by
  intro α hα n
  let a (bits : Fin n → Bool) (i : Fin n) : ℝ :=
    (i.val : ℝ) + 1 + (if bits i then 1 / 2 else 0)
  let l (bits : Fin n → Bool) (i : Fin n) : ℝ := a bits i ^ (-α)
  have hlo (bits : Fin n → Bool) (i : Fin n) : (i.val : ℝ) + 1 ≤ a bits i := by
    dsimp [a]
    split <;> linarith
  have hhi (bits : Fin n → Bool) (i : Fin n) : a bits i ≤ (i.val : ℝ) + 1 + 1 / 2 := by
    dsimp [a]
    split <;> linarith
  have hpos (bits : Fin n → Bool) (i : Fin n) : 0 < a bits i :=
    lt_of_lt_of_le (by positivity) (hlo bits i)
  have hlt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : y ^ (-α) < x ^ (-α) :=
    Real.rpow_lt_rpow_of_neg hx hxy (neg_neg_of_pos hα)
  refine ⟨fun b ↦ Matrix.diagonal (l b), l, ?_, fun b ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · intro b c h
    funext i
    have he : l b i = l c i := by simpa using congrFun (congrFun h i) i
    cases hb : b i <;> cases hc : c i
    · rfl
    · exfalso
      exact (ne_of_lt (hlt (hpos b i) (by simp [a, hb, hc]))) he.symm
    · exfalso
      exact (ne_of_lt (hlt (hpos c i) (by simp [a, hb, hc]))) he
    · rfl
  · exact Matrix.posSemidef_diagonal_iff.mpr (fun i ↦ Real.rpow_nonneg (hpos b i).le _)
  · intro i j hij
    apply hlt (hpos b i)
    have hgap : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    linarith [hhi b i, hlo b j]
  · exact Matrix.charpoly_diagonal _
  · intro i
    have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    constructor
    · rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (hpos b i) (by linarith [hhi b i]) (neg_nonpos.mpr hα.le)
    · exact Real.rpow_le_rpow_of_nonpos (by positivity) (hlo b i) (neg_nonpos.mpr hα.le)
