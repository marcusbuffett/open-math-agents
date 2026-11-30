import Mathlib

/-!
# Localization of Bernstein center

Source: https://mathoverflow.net/questions/409999
Credit: @marcusbuffett
-/

namespace OMA.S_mo_409999

open scoped BigOperators

open scoped TensorProduct

/-- A finite algebra over its centre has a nonzero specialisation at every
central character. More generally the same is true for an embedded central
subalgebra `Z` over which the algebra is finite. The tensor product has a left
action of `A` by multiplication on the second factor. The equality below
identifies the action of each central element with its value under the character. -/
theorem main : ∀ (k Z A : Type*) [Field k] [IsAlgClosed k] [CommRing Z] [Ring A]
    [Algebra k Z] [Algebra Z A] [Module.Finite Z A]
    (_ : Function.Injective (algebraMap Z A)) (χ : Z →ₐ[k] k),
    let p := RingHom.ker χ.toRingHom
    letI : p.IsPrime := RingHom.ker_isPrime χ.toRingHom
    Nontrivial (p.ResidueField ⊗[Z] A) ∧
      ∀ z : Z, algebraMap Z p.ResidueField z =
        algebraMap Z p.ResidueField (algebraMap k Z (χ z)) := by
  sorry

end OMA.S_mo_409999
