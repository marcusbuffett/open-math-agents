import Mathlib

/-!
# When can I find a continuously-varying basis of eigenvectors for a non-simple eigenvalue?

Source: https://mathoverflow.net/questions/249360
Credit: @marcusbuffett

For a continuous eigenvalue branch, a continuous local basis exists
exactly when its geometric multiplicity is locally constant. The
matrices need only vary continuously and need not be self-adjoint. The criterion applies over both the real and complex fields.
-/

namespace OMA.S_mo_249360

open Filter
open scoped Topology

abbrev End (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)

def eigenspace {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (A : End 𝕜 n) (a : 𝕜) :
    Submodule 𝕜 (Fin n → 𝕜) :=
  LinearMap.ker (A - a • 1).toLinearMap

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (A : ℝ → End 𝕜 n) (a : ℝ → 𝕜) (t₀ : ℝ),
      Continuous A → Continuous a →
      let k := Module.finrank 𝕜 (eigenspace (A t₀) (a t₀))
      (∀ᶠ t in 𝓝 t₀, Module.finrank 𝕜 (eigenspace (A t) (a t)) = k) ↔
      ∃ (U : Set ℝ) (b : ℝ → Fin k → (Fin n → 𝕜)),
        IsOpen U ∧ t₀ ∈ U ∧
        (∀ i, ContinuousOn (fun t => b t i) U) ∧
        ∀ t ∈ U, LinearIndependent 𝕜 (b t) ∧
          Submodule.span 𝕜 (Set.range (b t)) = eigenspace (A t) (a t) := by
  sorry

end OMA.S_mo_249360
