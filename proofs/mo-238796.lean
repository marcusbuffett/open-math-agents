import OMAStatements.S_mo_238796
import Mathlib

open Filter Topology LSeries OMA.S_mo_238796

theorem OMA.solution : type_of% @OMA.S_mo_238796.main := by
  classical
  intro f a
  refine ⟨?_, fun h ↦ ⟨coefficients f, h⟩⟩
  rintro ⟨c, hc⟩
  let tail (n k : ℕ) : ℂ := if n < k then c k else 0
  have term_tail (s : ℂ) (n k : ℕ) :
      term (tail n) s k = if n < k then term c s k else 0 := by
    by_cases hk : k = 0
    · simp [hk]
    · by_cases h : n < k <;> simp [tail, h, term_of_ne_zero hk]
  have hs (s : ℂ) (h : a < s.re) (n : ℕ) : LSeriesSummable (tail n) s := by
    unfold LSeriesSummable
    exact (((hc s h).LSeriesSummable.indicator (Set.Ioi n))).congr fun k ↦ by
      simp [Set.indicator, term_tail]
  have hstep (s : ℂ) (h : a < s.re) (n : ℕ) :
      LSeries (tail n) s = term c s (n + 1) + LSeries (tail (n + 1)) s := by
    rw [LSeries, (hs s h n).tsum_eq_add_tsum_ite (n + 1)]
    rw [term_tail, if_pos (Nat.lt_succ_self _)]
    congr 1
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = n + 1
    · subst k
      simp [tail]
    · have he : (n < k) = (n + 1 < k) := propext (by omega)
      simp [hk, term_tail, he]
  have hlim (n : ℕ) (hr : ∀ s : ℂ, a < s.re → seriesResidual f n s = LSeries (tail n) s) :
      coefficients f (n + 1) = c (n + 1) := by
    have habs : abscissaOfAbsConv (tail n) < ⊤ := by
      have hh : a < ((a + 1 : ℝ) : ℂ).re := by simp
      exact (hs _ hh n).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
    have hl := tendsto_cpow_mul_atTop
      (f := tail n) (fun k (hk : k ≤ n) ↦ if_neg (not_lt_of_ge hk)) habs
    have he : ∀ᶠ x : ℝ in atTop, (n + 1 : ℂ) ^ (x : ℂ) * LSeries (tail n) x =
        (n + 1 : ℂ) ^ (x : ℂ) * seriesResidual f n x := by
      filter_upwards [eventually_gt_atTop a] with x hx
      rw [hr _ (by simpa using hx)]
    simpa [coefficients, tail] using (hl.congr' he).limUnder_eq
  have hr (n : ℕ) (s : ℂ) (h : a < s.re) : seriesResidual f n s = LSeries (tail n) s := by
    induction n generalizing s with
    | zero =>
        rw [seriesResidual, ← (hc s h).LSeries_eq]
        exact LSeries_congr (fun {k} hk ↦ (if_pos (Nat.pos_of_ne_zero hk)).symm) s
    | succ n ih =>
        change seriesResidual f n s - coefficients f (n + 1) / (n + 1 : ℂ) ^ s = _
        rw [ih s h, hlim n ih, hstep s h,
          term_of_ne_zero (Nat.succ_ne_zero n)]
        push_cast
        ring
  intro s h
  apply (LSeriesHasSum_congr s (f s) (f := coefficients f) (g := c) ?_).mpr (hc s h)
  intro n hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => exact hlim n (hr n)
