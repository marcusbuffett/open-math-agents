import Mathlib

/-! Source: https://mathoverflow.net/questions/228203 -/

namespace OMA.S_mo_228203

open MeasureTheory ProbabilityTheory
open scoped unitInterval

abbrev Replicate := Bool × ℕ
abbrev Fresh := Replicate × Bool
abbrev Inputs := (I × I) × I
abbrev Index := Fin 3 ⊕ Fresh

def original {Ω : Type} (X : Index → Ω → I) (ω : Ω) : Inputs :=
  ((X (.inl 0) ω, X (.inl 1) ω), X (.inl 2) ω)

def replicate {Ω : Type} (X : Index → Ω → I) (p : Replicate) (ω : Ω) : Inputs :=
  ((if p.1 then X (.inr (p, false)) ω else X (.inl 0) ω,
    if p.1 then X (.inl 1) ω else X (.inr (p, false)) ω), X (.inr (p, true)) ω)

def output {Ω : Type} (F : Inputs → I) (X : Index → Ω → I) (ω : Ω)
    (p : Replicate) : I := F (replicate X p ω)

/-- Independent fair binary coordinates give a counterexample even when all the replicated outputs are independent. -/
theorem main : ∃ (Ω : Type) (M : MeasurableSpace Ω) (_ : @StandardBorelSpace Ω M)
    (μ : @Measure Ω M) (_ : IsProbabilityMeasure μ)
    (X : Index → Ω → I) (F : Inputs → I),
  (∀ j, Measurable (X j)) ∧ Measurable F ∧
  ProbabilityTheory.iIndepFun X μ ∧ (∀ j k, μ.map (X j) = μ.map (X k)) ∧
  ProbabilityTheory.iIndepFun (fun p ω => output F X ω p) μ ∧
  ∃ hm : Measurable (output F X),
    ¬ ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (output F X) inferInstance) hm.comap_le
      (F ∘ original X) (Prod.fst ∘ original X) μ := by sorry

end OMA.S_mo_228203
