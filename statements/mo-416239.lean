import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.Data.ENNReal.Basic

/-!
# Categories in which finite powers commute with filtered colimits

Source: https://mathoverflow.net/questions/416239
Credit: @marcusbuffett
-/

namespace OMA.S_mo_416239

open scoped ENNReal

open CategoryTheory CategoryTheory.Limits Preorder

/-- For a complete lattice as a thin category, every positive finite power
is the identity and its zeroth power is the constant terminal-object functor. -/
def latticePower (P : Type*) [CompleteLattice P] : ℕ → P ⥤ P
  | 0 => (Functor.const P).obj ⊤
  | _ + 1 => 𝟭 P

/-- Multiplying a nondistributive complete lattice by the extended
nonnegative real line gives a class of examples. The lack of a right
adjoint to meeting with some element is the obstruction to cartesian closure. -/
theorem main :
    ∀ (L : Type) [CompleteLattice L] (a b c : L),
      ¬ a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c) →
      HasFiniteProducts (ULift.{0} (L × ℝ≥0∞)) ∧ HasColimits (ULift.{0} (L × ℝ≥0∞)) ∧
      (∀ n, PreservesFilteredColimits (latticePower (ULift.{0} (L × ℝ≥0∞)) n)) ∧
      (∃ x : ULift.{0} (L × ℝ≥0∞), ¬ ∃ r : (ULift.{0} (L × ℝ≥0∞)) → (ULift.{0} (L × ℝ≥0∞)),
        GaloisConnection (fun y => x ⊓ y) r) ∧
      ¬ IsLocallyFinitelyPresentable.{0} (ULift.{0} (L × ℝ≥0∞)) := by
  sorry

end OMA.S_mo_416239
