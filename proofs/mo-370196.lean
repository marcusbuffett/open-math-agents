import OMAStatements.S_mo_370196
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_370196.main := by
  intro R _ p _ _
  have criterion {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) :
      f.Flat ↔ ∀ (n : ℕ) (a : Fin n → S) (x : Fin n → T),
        (∑ i, f (a i) * x i) = 0 →
        ∃ (k : ℕ) (b : Fin n → Fin k → S) (y : Fin k → T),
          (∀ i, x i = ∑ j, f (b i j) * y j) ∧
          (∀ j, (∑ i, a i * b i j) = 0) := by
    let : Algebra S T := f.toAlgebra
    change Module.Flat S T ↔ _
    have hsmul (a : S) (x : T) : a • x = f a * x := rfl
    simpa only [Module.IsTrivialRelation, hsmul] using
      (Module.Flat.iff_forall_isTrivialRelation (R := S) (M := T))
  exact criterion (frobenius R p)
