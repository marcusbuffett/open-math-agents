import Mathlib

/-!
# CM Hodge structures

Source: https://mathoverflow.net/questions/148960
Credit: @marcusbuffett

For a pure rational Hodge structure of weight w, H p denotes the
summand of bidegree (p, w - p). The ring embedding specifies the
number field acting by endomorphisms of the Hodge structure.
-/

namespace OMA.S_mo_148960

open scoped TensorProduct

noncomputable def conjugation (V : Type) [AddCommGroup V] [Module ℚ V] :
    ℂ ⊗[ℚ] V →ₗ[ℚ] ℂ ⊗[ℚ] V :=
  TensorProduct.map (Complex.conjAe.toLinearMap.restrictScalars ℚ) LinearMap.id

def HodgeDecomposition (V : Type) [AddCommGroup V] [Module ℚ V]
    (w : ℤ) (H : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) : Prop :=
  iSupIndep H ∧ (⨆ p, H p) = ⊤ ∧
    ∀ p z, z ∈ H p ↔ conjugation V z ∈ H (w - p)

theorem main :
    ∀ (V F : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
      [Field F] [NumberField F]
      (w : ℤ) (H : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (ρ : F →+* Module.End ℚ V),
      HodgeDecomposition V w H → Function.Injective ρ →
      (∀ a p z, z ∈ H p → TensorProduct.map LinearMap.id (ρ a) z ∈ H p) →
      Module.finrank ℚ F = Module.finrank ℚ V →
      NumberField.IsCMField F := by
  sorry

end OMA.S_mo_148960
