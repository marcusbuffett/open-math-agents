import Mathlib

/-!
# Does integral closure commute with pushforward

Source: https://mathoverflow.net/questions/202455
Credit: @marcusbuffett

Use the blow-up of the rational affine plane at the origin. On the chart
with coordinates x and t = y/x take the ideal (x²,t²), and on the other
chart take the unit ideal. These glue because t is invertible on the
overlap. The blow-up is proper and birational and its two affine plane
charts are normal. In this chart presentation, pushforward on the affine
base is contraction along x ↦ x and y ↦ xt, since the unit ideal on the
second chart imposes no condition.
-/

namespace OMA.S_mo_202455

open MvPolynomial

abbrev Plane := MvPolynomial (Fin 2) ℚ

noncomputable def chart : Plane →ₐ[ℚ] Plane :=
  MvPolynomial.aeval ![X 0, X 0 * X 1]

noncomputable def chartIdeal : Ideal Plane := Ideal.span {X 0 ^ 2, X 1 ^ 2}

def IntegralOverIdeal {R : Type} [CommRing R] (I : Ideal R) (z : R) : Prop :=
  ∃ p : Polynomial R, p.Monic ∧ p.eval z = 0 ∧
    ∀ i, p.coeff i ∈ I ^ (p.natDegree - i)

theorem main : IntegralOverIdeal chartIdeal (chart (X 1)) ∧
    ¬ IntegralOverIdeal (chartIdeal.comap chart.toRingHom) (X 1) := by
  sorry

end OMA.S_mo_202455
