import OMAStatements.S_mo_292634

open OMA.S_mo_292634
open scoped BigOperators

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_292634.main := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := AlgebraicClosure (ZMod 2)
  let φ : CommRingCat.of (ZMod 2) ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (algebraMap (ZMod 2) K)
  let f := Spec.map φ
  have hφ : φ.hom.IsIntegral := fun x => Algebra.IsIntegral.isIntegral x
  have : IsIntegralHom f := IsIntegralHom.SpecMap_iff.mpr hφ
  refine ⟨_, _, f, inferInstance, inferInstance, ValuativeCriterion.iff.mpr ⟨?_, ?_⟩, ?_⟩
  · have h : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  · exact IsSeparated.valuativeCriterion f
  · intro h
    have hf : φ.hom.FiniteType := (HasRingHomProperty.Spec_iff
      (P := @LocallyOfFiniteType)).mp h
    have hm : Module.Finite (ZMod 2) K := RingHom.finite_algebraMap.mp (hφ.to_finite hf)
    have : Finite K := Module.finite_of_finite (ZMod 2)
    exact not_finite K
