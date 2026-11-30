import OMAStatements.S_mo_347908
import Mathlib

open Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_347908.main := by
  intro K L _ _ _ _ _ _ _ n f α perm g _ _ _ _ hperm
  let y := MvPolynomial.aeval α g
  let S := Finset.univ.image fun σ => MvPolynomial.aeval (fun i => α (perm σ i)) g
  change (minpoly K y).map (algebraMap K L) = ∏ z ∈ S, (X - C z) ∧
    ∀ P : Polynomial K, P.map (algebraMap K L) = ∏ z ∈ S, (X - C z) →
      P = minpoly K y
  let c := ConjRootClass.mk K y
  have hvalue (σ : L ≃ₐ[K] L) :
      MvPolynomial.aeval (fun i => α (perm σ i)) g = σ y := by
    have hmap : σ.toAlgHom.comp (MvPolynomial.aeval α) =
        MvPolynomial.aeval (fun i => α (perm σ i)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa using hperm σ i
    exact (DFunLike.congr_fun hmap g).symm
  have hcarrier : c.carrier = ↑S := by
    ext z
    rw [ConjRootClass.mem_carrier, ConjRootClass.mk_eq_mk, IsConjRoot,
      Normal.minpoly_eq_iff_mem_orbit L, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, Finset.mem_univ _, (hvalue σ).trans hσ⟩
    · rintro ⟨σ, _, hσ⟩
      exact ⟨σ, (hvalue σ).symm.trans hσ⟩
  let : Fintype c.carrier := Fintype.ofFinset S (fun z => by rw [hcarrier]; rfl)
  have hset : c.carrier.toFinset = S := by ext z; simp [hcarrier]
  have hp : (minpoly K y).map (algebraMap K L) = ∏ z ∈ S, (X - C z) := by
    simpa only [hset, c, ConjRootClass.minpoly_mk] using ConjRootClass.minpoly.map_eq_prod c
  exact ⟨hp, fun P hP => Polynomial.map_injective _ (algebraMap K L).injective (hP.trans hp.symm)⟩
