import OMAStatements.S_mo_473109

open OMA.S_mo_473109
open scoped BigOperators

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_473109.main := by
  intro p n hp
  classical
  let m := p - 1
  have hm : 0 < m := by
    dsimp [m]
    have := hp.out.two_le
    omega
  let A (i : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) (ZMod p) := X i ^ m
  let earlier (i : Fin (n + 1)) := Finset.univ.filter (· < i)
  let T (i : Fin (n + 1)) := A i ^ (n + 1 - i.val) *
    ∏ j ∈ earlier i, (A i - A j)
  let P := ∑ i, T i
  have hP (x : Fin (n + 1) → ZMod p) (hx : x ≠ 0) : eval x P = 1 := by
    let s := Finset.univ.filter (fun i : Fin (n + 1) ↦ x i ≠ 0)
    have hs : s.Nonempty := by
      by_contra! h
      apply hx
      funext i
      by_contra hi
      exact Finset.notMem_empty i (h ▸ (show i ∈ s by simpa [s] using hi))
    let i := s.min' hs
    have hi : x i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    have hbefore (j : Fin (n + 1)) (hj : j < i) : x j = 0 := by
      by_contra h
      exact (not_le_of_gt hj) (Finset.min'_le s j (by simp [s, h]))
    have hEval (j : Fin (n + 1)) : eval x (A j) = if x j = 0 then 0 else 1 := by
      by_cases hj : x j = 0
      · simp [A, hj, hm.ne']
      · simpa [A, m, hj] using ZMod.pow_card_sub_one_eq_one hj
    have hpos (j : Fin (n + 1)) : n + 1 - j.val ≠ 0 := by
      have := j.isLt
      omega
    rw [show P = ∑ j, T j by rfl, map_sum, Finset.sum_eq_single i]
    · simp only [T, map_mul, map_pow, map_prod, map_sub, hEval, if_neg hi, one_pow]
      rw [one_mul]
      apply Finset.prod_eq_one
      intro j hj
      simp [hbefore j (Finset.mem_filter.mp hj).2]
    · intro j _ hji
      simp only [T, map_mul, map_pow, map_prod, map_sub, hEval]
      by_cases hj : x j = 0
      · simp [hj, hpos]
      · have hij : i < j := lt_of_le_of_ne
          (Finset.min'_le s j (by simp [s, hj])) (Ne.symm hji)
        have hz : i ∈ earlier j := by simp [earlier, hij]
        rw [Finset.prod_eq_zero hz (by simp [hi, hj]), mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  refine ⟨m * (n + 1), P, Nat.mul_pos hm (Nat.succ_pos _), ?_, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro i _
    have hAi (j : Fin (n + 1)) : (A j).IsHomogeneous m :=
      isHomogeneous_X_pow j m
    have he : (earlier i).card = i.val := by
      have h : earlier i = Finset.Iio i := by ext j; simp [earlier]
      rw [h, Fin.card_Iio]
    have hdeg : m * (n + 1 - i.val) + ∑ _ ∈ earlier i, m = m * (n + 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul, he]
      rw [Nat.cast_id, Nat.mul_comm i.val m, ← Nat.mul_add]
      congr 1
      have := i.isLt
      omega
    rw [← hdeg]
    exact ((hAi i).pow _).mul
      (IsHomogeneous.prod _ _ _ (fun j _ ↦ (hAi i).sub (hAi j)))
  · intro h
    let x : Fin (n + 1) → ZMod p := fun _ ↦ 1
    have hx : x ≠ 0 := by
      intro h
      exact one_ne_zero (congrFun h 0)
    have h' := hP x hx
    rw [h, map_zero] at h'
    exact zero_ne_one h'
  · intro x hx
    rw [hP x hx]
    exact one_ne_zero
