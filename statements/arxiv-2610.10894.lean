import Mathlib

namespace OMA.S_arxiv_2610_10894

open Matrix

noncomputable def r : ℂ := (Real.sqrt 3 : ℝ)
noncomputable def z : ℂ := (-1 + r * Complex.I) / 2
noncomputable def zeta12 : ℂ := (r + Complex.I) / 2
noncomputable def alpha : ℂ := 1 / (z - 1)
noncomputable def beta : ℂ := (1 + Complex.I) / (z * (z - 1))

noncomputable def h29 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, alpha, 0, 0;
    star alpha, 1, alpha, beta;
    0, star alpha, 1, alpha;
    0, star beta, star alpha, 1]

def signature : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1, 1, 1, -1]

/-- Proposition 14.1 of Ángel Cano, Hector Castro, and Nikolay Gusevskii,
*Splitting fields of complex hyperbolic groups: matrix extraction, Hermitian
descent, and spectral fields*, arXiv:2610.10894. In the complex embedding, the
norm from Q(ζ₁₂) to Q(√3) multiplies an element by its complex conjugate.
The displayed quotient of determinants is the norm of (1 + ζ₁₂)/3. -/
theorem main :
    h29.det = -(2 + r) / 9 ∧
      h29.det / signature.det = (2 + r) / 9 ∧
      (2 + r) / 9 = ((1 + zeta12) / 3) * star ((1 + zeta12) / 3) := by
  sorry

end OMA.S_arxiv_2610_10894
