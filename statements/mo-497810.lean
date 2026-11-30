import Mathlib

/-!
# Centralizer of Zariski dense subgroups in semisimple Lie groups

Source: https://mathoverflow.net/questions/497810
Credit: @marcusbuffett

The real algebraic group is presented in affine coordinates. Its adjoint
action is specified by its regular coordinate functions and by the
differential along the adjoint one-parameter subgroups. Zariski density
means that a polynomial vanishing on the image vanishes on the whole group.
-/

namespace OMA.S_mo_497810

theorem main :
    ∀ (Γ H L I J : Type) [Group Γ] [Group H] [LieRing L] [LieAlgebra ℝ L]
      [LieAlgebra.IsSemisimple ℝ L] (b : Module.Basis J ℝ L) (c : H → I → ℝ)
      (ρ : Γ →* H) (Ad : H →* (L ≃ₗ[ℝ] L)),
      (∀ (p : MvPolynomial I ℝ), (∀ γ, MvPolynomial.eval (c (ρ γ)) p = 0) →
        ∀ g, MvPolynomial.eval (c g) p = 0) →
      (∀ v j, ∃ p : MvPolynomial I ℝ,
        ∀ g, MvPolynomial.eval (c g) p = b.repr (Ad g v) j) →
      (∀ y : L, ∃ e : ℝ → H, ∀ v j,
        HasDerivAt (fun t => b.repr (Ad (e t) v) j) (b.repr ⁅y, v⁆ j) (0 : ℝ)) →
      ∀ v : L, (∀ γ, Ad (ρ γ) v = v) ↔ v = 0 := by
  sorry

end OMA.S_mo_497810
