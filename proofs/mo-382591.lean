import OMAStatements.S_mo_382591
import Mathlib

open OMA.S_mo_382591
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_382591.main := by
  intro A eigenvalue x heigenvalue ⟨hx, heq⟩ anchors c hc hdom
  have hbound (i : ℕ) : x i ≤ ∑ a ∈ anchors, c a i * x a := by
    have hs : HasSum (fun j ↦ ∑ a ∈ anchors, c a i * ((A a j : ℝ) * x j))
        (∑ a ∈ anchors, c a i * (eigenvalue * x a)) := by
      exact hasSum_sum fun a _ ↦ (heq a).mul_left (c a i)
    apply le_of_mul_le_mul_left _ heigenvalue
    calc
      eigenvalue * x i ≤ ∑ a ∈ anchors, c a i * (eigenvalue * x a) := by
        rw [← (heq i).tsum_eq, ← hs.tsum_eq]
        apply (heq i).summable.tsum_le_tsum _ hs.summable
        intro j
        simpa only [Finset.sum_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right (hdom i j) (hx j).le
      _ = eigenvalue * ∑ a ∈ anchors, c a i * x a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hsum : Summable x := by
    apply Summable.of_nonneg_of_le (fun i ↦ (hx i).le) hbound
    exact summable_sum fun a ha ↦ (hc a ha).2.mul_right (x a)
  let total := ∑' i, x i
  have htotal : 0 < total := hsum.tsum_pos (fun i ↦ (hx i).le) 0 (hx 0)
  refine ⟨fun i ↦ x i / total, ⟨fun i ↦ div_pos (hx i) htotal, ?_⟩, ?_⟩
  · intro i
    simpa only [mul_div_assoc] using (heq i).div_const total
  · rw [← div_self htotal.ne']
    exact hsum.hasSum.div_const total
