import OMAStatements.S_arxiv_1907_05379

open Polynomial

private theorem realPartDifference (z w : ℂ) (h : z ≠ w) :
    (z / (z - w)).re - 1 / 2 =
      (Complex.normSq z - Complex.normSq w) / (2 * Complex.normSq (z - w)) := by
  have hp := (Complex.normSq_pos.mpr (sub_ne_zero.mpr h)).ne'
  rw [Complex.div_re]
  field_simp
  simp only [Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_05379.main := by
  intro g hg hunit z hz
  classical
  by_cases he : g.eval z = 0
  · exact hunit z he
  have hsplit : g.Splits := IsAlgClosed.splits _
  have hzero : g ≠ 0 := by rintro rfl; simp at hg
  have hnonempty : g.roots ≠ ∅ := by
    intro h
    rw [hsplit.natDegree_eq_card_roots, h] at hg
    simp at hg
  have hsum : (g.roots.map (fun w => z / (z - w))).sum = (g.natDegree : ℂ) / 2 := by
    have h := congrArg (fun a : ℂ => z * a) (hsplit.eval_derivative_div_eval_of_ne_zero he)
    change z * (g.derivative.eval z / g.eval z) =
      z * (g.roots.map fun w => 1 / (z - w)).sum at h
    rw [← Multiset.sum_map_mul_left] at h
    simp only [mul_one_div] at h
    rw [← h, ← mul_div_assoc, sub_eq_zero.mp hz, mul_div_cancel_right₀ _ he]
  let r : ℂ → ℝ := fun w => (z / (z - w)).re
  have hr : (g.roots.map r).sum = (g.natDegree : ℝ) / 2 := by
    have h := congrArg Complex.reAddGroupHom hsum
    simpa [r, map_multiset_sum, Multiset.map_map, Function.comp_def, Complex.div_ofNat_re] using h
  have hc : (g.roots.map (fun _ => (1 / 2 : ℝ))).sum = (g.natDegree : ℝ) / 2 := by
    simp [hsplit.natDegree_eq_card_roots, div_eq_mul_inv, nsmul_eq_mul]
  have hdiff (w : ℂ) (hw : w ∈ g.roots) :
      r w - 1 / 2 = (‖z‖ ^ 2 - 1) / (2 * Complex.normSq (z - w)) ∧
        0 < 2 * Complex.normSq (z - w) := by
    have hwg := (mem_roots hzero).mp hw
    have hne : z ≠ w := by rintro rfl; exact he hwg
    refine ⟨?_, mul_pos (by norm_num) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hne))⟩
    rw [realPartDifference z w hne, Complex.normSq_eq_norm_sq z,
      Complex.normSq_eq_norm_sq w, hunit w hwg, one_pow]
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · have hs := Multiset.sum_lt_sum_of_nonempty (f := r) (g := fun _ => (1 / 2 : ℝ)) hnonempty
      (fun w hw => by
        have ⟨heq, hp⟩ := hdiff w hw
        have hn : ‖z‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg z]
        linarith [div_neg_of_neg_of_pos hn hp])
    rw [hr, hc] at hs
    exact (lt_irrefl _ hs).elim
  · exact h
  · have hs := Multiset.sum_lt_sum_of_nonempty (f := fun _ => (1 / 2 : ℝ)) (g := r) hnonempty
      (fun w hw => by
        have ⟨heq, hp⟩ := hdiff w hw
        have hn : 0 < ‖z‖ ^ 2 - 1 := by nlinarith [norm_nonneg z]
        linarith [div_pos hn hp])
    rw [hr, hc] at hs
    exact (lt_irrefl _ hs).elim
