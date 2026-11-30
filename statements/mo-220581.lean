import Mathlib

/-!
# Homogeneous polynomials on $\mathbb{P}^5$ which vanish on $\mathbb{P}^2$

Source: https://mathoverflow.net/questions/220581
Credit: @marcusbuffett

Use monomial coordinates for homogeneous forms. A monomial in the six
Veronese coordinates is a multiset of unordered pairs from three variables.
Substitution flattens those pairs, adding the coefficients of monomials
with the same resulting multiset. The kernel is the space of forms
vanishing on the Veronese surface. Its dimension in degree d is
choose(d + 5, d) − choose(2d + 2, 2d), giving 6 quadrics and 28 cubics.
-/

namespace OMA.S_mo_220581

def flatten (d : ℕ) (m : Sym (Sym2 (Fin 3)) d) : Sym (Fin 3) (2 * d) :=
  ⟨m.val.bind Sym2.toMultiset, by
    have h (s : Multiset (Sym2 (Fin 3))) :
        (s.bind Sym2.toMultiset).card = 2 * s.card := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.cons_bind, Multiset.card_add, Sym2.card_toMultiset, ih,
          Multiset.card_cons]
        omega
    rw [h, m.property]⟩

noncomputable def substitute (d : ℕ) :
    (Sym (Sym2 (Fin 3)) d →₀ ℂ) →ₗ[ℂ] (Sym (Fin 3) (2 * d) →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (flatten d)

theorem main : ∀ d : ℕ, Function.Surjective (substitute d) ∧
    Module.finrank ℂ (LinearMap.ker (substitute d)) =
      (d + 5).choose d - (2 * d + 2).choose (2 * d) := by
  sorry

end OMA.S_mo_220581
