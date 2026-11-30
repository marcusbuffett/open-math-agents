import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Source: https://mathoverflow.net/questions/417378 -/

namespace OMA.S_mo_417378

open scoped BigOperators

/-- The indicator that an undirected edge crosses a cut. -/
def crosses {V : Type*} (color : V → Bool) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => if color u = color v then 0 else 1, by
    intro u v
    by_cases h : color u = color v
    · simp only [if_pos h, if_pos h.symm]
    · simp only [if_neg h, if_neg (Ne.symm h)]⟩

/-- In a planar triangulation, including its outer face, every edge is incident to two
triangular faces. Counting the incidences shows that every cut contains at most two thirds
of the edges. The statement uses the endpoints and ordered corners of the embedding. -/
theorem main :
    ∀ (V E F : Type*) [Fintype E] [Fintype F] [DecidableEq E]
      (ends : E → Sym2 V) (corners : F → Fin 3 → V) (edges : F → Fin 3 → E),
      (∀ f i, ends (edges f i) = s(corners f i, corners f (i + 1))) →
      (∀ e, (Finset.univ.filter (fun p : F × Fin 3 => edges p.1 p.2 = e)).card = 2) →
      ∀ color : V → Bool, 3 * (∑ e : E, crosses color (ends e)) ≤
        2 * Fintype.card E := by sorry

end OMA.S_mo_417378
