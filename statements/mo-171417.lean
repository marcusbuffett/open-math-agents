import Mathlib

/-!
# Adjoint action of semi-direct product

Source: https://mathoverflow.net/questions/171417
Credit: @marcusbuffett

In the product chart at the identity, the adjoint map of the
semidirect product is the sum of the two partial derivatives of
conjugation. The first comes from conjugation by h after applying
the action of g on H. The second has the ordinary conjugation on G
and a correction in H obtained by differentiating the action on
the fixed element h inverse. The differentiability hypothesis is
the one furnished by the Lie-group structure.
-/

namespace OMA.S_mo_171417

open scoped Manifold

def productConj {H G : Type} [Group H] [Group G] (φ : G →* MulAut H)
    (h : H) (g : G) (p : H × G) : H × G :=
  let c : H ⋊[φ] G := ⟨h, g⟩
  let x : H ⋊[φ] G := ⟨p.1, p.2⟩
  let y := c * x * c⁻¹
  (y.left, y.right)

theorem main :
  ∀ (H G E F MH MG : Type) [Group H] [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace MH] [TopologicalSpace MG]
    (I : ModelWithCorners ℝ E MH) (J : ModelWithCorners ℝ F MG)
    [TopologicalSpace H] [ChartedSpace MH H] [TopologicalSpace G] [ChartedSpace MG G]
    (φ : G →* MulAut H) (h : H) (g : G),
    MDifferentiableAt (I.prod J) (I.prod J) (productConj φ h g) (1, 1) →
    ∀ v : TangentSpace (I.prod J) ((1, 1) : H × G),
      mfderiv (I.prod J) (I.prod J) (productConj φ h g) (1, 1) v =
        (show E × F from
          mfderiv I (I.prod J) (fun x : H => (h * φ g x * h⁻¹, (1 : G))) 1 v.1) +
        (show E × F from mfderiv J (I.prod J)
          (fun y : G => (h * φ (g * y * g⁻¹) h⁻¹, g * y * g⁻¹)) 1 v.2) := by
  sorry

end OMA.S_mo_171417
