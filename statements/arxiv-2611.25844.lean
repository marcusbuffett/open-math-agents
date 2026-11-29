import Mathlib

namespace OMA.S_arxiv_2611_25844

open MeasureTheory
open scoped BigOperators InnerProductSpace

abbrev Poly (d n : ℕ) := ↥(MvPolynomial.restrictTotalDegree (Fin d) ℂ n)

noncomputable def value {d n : ℕ} (x : Fin d → ℝ) (p : Poly d n) : ℂ :=
  MvPolynomial.eval (fun j => (x j : ℂ)) p.val

/-- Corollary 10.4 of Xinpeng Huang, *Polynomial Spaces Are Locally Paley–Wiener:
Local Spectral Geometry, Sampling, and Interpolation*, arXiv:2611.25844.
At exact cardinality, the weighted polynomial norm identity holds exactly
when the weights are Christoffel weights and the normalized kernels form
an orthonormal basis. The linear equivalence presents the L² polynomial space
as a complex inner product space. -/
theorem main :
    ∀ (d n : ℕ) (D : Set (Fin d → ℝ)), IsCompact D → Convex ℝ D →
      (interior D).Nonempty → (∀ x, x ∈ D ↔ -x ∈ D) →
      ∀ (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ], μ Dᶜ = 0 →
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
        (e : Poly d n ≃ₗ[ℂ] E),
      (∀ p : Poly d n, ‖e p‖ ^ 2 = ∫ x, ‖value x p‖ ^ 2 ∂μ) →
      ∀ (Λ : Finset (Fin d → ℝ)), (Λ : Set (Fin d → ℝ)) ⊆ D →
      Λ.card = Module.finrank ℂ E →
      ∀ (K : Λ → E) (ω : Λ → ℝ), (∀ i, 0 < ω i) →
      (∀ i v, ⟪K i, v⟫_ℂ = value i.val (e.symm v)) →
      ((∀ p : Poly d n, ‖e p‖ ^ 2 = ∑ i : Λ, ω i * ‖value i.val p‖ ^ 2) ↔
        (∀ i, ω i = (‖K i‖ ^ 2)⁻¹) ∧
        ∃ b : OrthonormalBasis Λ ℂ E, ∀ i, b i = (↑(‖K i‖⁻¹) : ℂ) • K i) := by
  sorry

end OMA.S_arxiv_2611_25844
