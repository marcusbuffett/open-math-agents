import OMAStatements.S_mo_430803

open OMA.S_mo_430803
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_430803.main := by
  intro N K L X f lo hi _hRank hDesign hDiff hBounds i j
  obtain ⟨M, a, b, w, hNonneg, hTotal, hOrder, hAxis, hFit⟩ := hDesign j
  let slope (p : Fin M) := (f (X (b p)) i - f (X (a p)) i) /
    (X (b p) j - X (a p) j)
  have hSlope (p : Fin M) : lo ≤ slope p ∧ slope p ≤ hi := by
    let g : ℝ → ℝ := fun t => f (line (X (a p)) j t) i
    have hd : Differentiable ℝ g := hDiff _ _ _
    obtain ⟨t, _, ht⟩ := exists_deriv_eq_slope g (hOrder p)
      hd.continuous.continuousOn hd.differentiableOn
    have ha : line (X (a p)) j (X (a p) j) = X (a p) := by
      funext l
      by_cases h : l = j <;> simp [line, h]
    have hb : line (X (a p)) j (X (b p) j) = X (b p) := by
      funext l
      by_cases h : l = j
      · simp [line, h]
      · simpa [line, h] using hAxis p l h
    have hg : deriv g t = slope p := by
      simpa only [g, ha, hb, slope] using ht
    have hh : lo ≤ deriv g t ∧ deriv g t ≤ hi := hBounds _ _ _ _
    exact hg ▸ hh
  have hValue : fittedSlope X (fun r => f (X r) i) j = ∑ p, w p * slope p := by
    rw [fittedSlope, hFit]
    apply Finset.sum_congr rfl
    intro p _
    congr 2
    ring
  rw [hValue]
  constructor
  · calc
      lo = ∑ p, w p * lo := by rw [← Finset.sum_mul, hTotal, one_mul]
      _ ≤ ∑ p, w p * slope p :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hSlope p).1 (hNonneg p)
  · calc
      (∑ p, w p * slope p) ≤ ∑ p, w p * hi :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hSlope p).2 (hNonneg p)
      _ = hi := by rw [← Finset.sum_mul, hTotal, one_mul]
