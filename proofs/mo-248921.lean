import OMAStatements.S_mo_248921

open OMA.S_mo_248921
open scoped BigOperators

open Finset

private theorem l1_le_sqrt_mul_l2 {n : ℕ} (u : Fin n → ℝ) :
    l1 u ≤ Real.sqrt n * l2 u := by
  have hs : 0 ≤ ∑ i : Fin n, u i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n))
    (fun i => |u i|) (fun _ => (1 : ℝ))
  simp [l1, sq_abs] at hcs ⊢
  have ha : 0 ≤ ∑ i : Fin n, |u i| := sum_nonneg fun i _ => abs_nonneg _
  have hb : 0 ≤ Real.sqrt n * l2 u :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he : (Real.sqrt n * l2 u)^2 = (∑ i : Fin n, u i ^ 2) * n := by
    rw [mul_pow, l2, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hs, mul_comm]
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_248921.main := by
  intro n a u v t _ hpos ht huv
  obtain ⟨hadd, hopt⟩ := huv
  dsimp only
  have hy : 0 ≤ l2 v := Real.sqrt_nonneg _
  have hzero : l2 (0 : Fin n → ℝ) = 0 := by simp [l2]
  have hη : 0 ≤ l1 a - (l1 u + t * l2 v) := by
    have hz := hopt 0
    rw [sub_zero, hzero, mul_zero, add_zero] at hz
    linarith
  have htriangle : l1 a ≤ l1 u + l1 v := by
    rw [← hadd]
    unfold l1
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => abs_add_le (u i) (v i)
  have hup : l1 a - (l1 u + t * l2 v) ≤ (Real.sqrt n - t) * l2 v := by
    rw [sub_mul]
    have := l1_le_sqrt_mul_l2 v
    linarith
  refine ⟨⟨hη, hup⟩, ?_, ?_⟩
  · intro δ hδ hδa
    let w : Fin n → ℝ := fun _ => δ
    have hx : l1 (a - w) = l1 a - (n : ℝ) * δ := by
      unfold l1
      simp only [Pi.sub_apply, w, abs_of_nonneg (sub_nonneg.mpr (hδa _)),
        abs_of_pos (hpos _)]
      simp [sum_sub_distrib]
    have hw : l2 w = Real.sqrt n * δ := by
      simp [l2, w, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
    have hop := hopt w
    rw [hx, hw] at hop
    have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    rw [sub_mul]
    nlinarith [congrArg (· * δ) hsq]
  · intro hlt
    have hz : l2 v = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hη.trans hup)) (mul_neg_of_neg_of_pos (sub_neg.mpr hlt)
        (lt_of_le_of_ne hy (Ne.symm hn)))
    refine ⟨?_, hz⟩
    rw [hz, mul_zero, add_zero] at hη hup
    linarith
