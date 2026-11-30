import Mathlib

/-! Source: https://mathoverflow.net/questions/56683 -/

namespace OMA.S_mo_56683

/-- A real value with strictly positive real weight. -/
abbrev WeightedValue := {w : ℝ // 0 < w} × ℝ

/-- Possible pairs of total weight and weighted first moment, including the empty sum. -/
def Summaries : AddSubmonoid (ℝ × ℝ) where
  carrier := {p | 0 ≤ p.1 ∧ (p.1 = 0 → p.2 = 0)}
  zero_mem' := ⟨le_rfl, fun _ => rfl⟩
  add_mem' := by
    intro p q hp hq
    change (0 ≤ p.1 ∧ _) at hp
    change (0 ≤ q.1 ∧ _) at hq
    change 0 ≤ p.1 + q.1 ∧ (p.1 + q.1 = 0 → p.2 + q.2 = 0)
    refine ⟨add_nonneg hp.1 hq.1, fun h => ?_⟩
    rw [hp.2 (by linarith [hp.1, hq.1]), hq.2 (by linarith [hp.1, hq.1]), add_zero]

/-- Store the weight and weighted first moment of an observation. -/
def encode (x : WeightedValue) : Summaries :=
  ⟨(x.1, x.1.val * x.2), le_of_lt x.1.property, fun h => by
    change x.1.val = 0 at h
    rw [h, zero_mul]⟩

/-- Recover the mean when the total weight is positive. -/
noncomputable def mean (s : Summaries) : ℝ := s.val.2 / s.val.1

/-- Positive weighted means form an algebra for finite multisets, with total weight and weighted first moment as additive coordinates. -/
theorem main : (∀ s : Summaries, s = 0 ∨ ∃! x : WeightedValue, encode x = s) ∧
    (∀ x y : WeightedValue,
      mean (encode x + encode y) =
        (x.1.val * x.2 + y.1.val * y.2) / (x.1.val + y.1.val)) ∧
    ∃! aggregate : Multiset Summaries →+ Summaries,
      (∀ s : Summaries, aggregate {s} = s) ∧
      ∀ groups : Multiset (Multiset Summaries),
        aggregate (groups.map aggregate) = aggregate groups.join := by sorry

end OMA.S_mo_56683
