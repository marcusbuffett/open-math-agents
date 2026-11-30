import OMAStatements.S_mo_281949

open OMA.S_mo_281949
open scoped BigOperators

open Polynomial

private noncomputable def reesMap {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* S) (I : Ideal R) : reesAlgebra I →+* reesAlgebra (I.map q) :=
  ((Polynomial.mapRingHom q).comp (reesAlgebra I).val.toRingHom).codRestrict
    (reesAlgebra (I.map q)).toSubring fun a => by
      intro i
      change (a.val.map q).coeff i ∈ I.map q ^ i
      rw [coeff_map, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem q (a.property i)

private theorem reesMap_surjective {R S : Type*} [CommRing R] [CommRing S]
    (q : R →+* S) (hq : Function.Surjective q) (I : Ideal R) :
    Function.Surjective (reesMap q I) := by
  classical
  intro b
  have h (i : ℕ) : ∃ a, a ∈ I ^ i ∧ q a = b.val.coeff i := by
    apply (Ideal.mem_map_iff_of_surjective q hq).mp
    rw [Ideal.map_pow]
    exact b.property i
  choose a ha hqa using h
  refine ⟨⟨∑ i ∈ b.val.support, monomial i (a i), ?_⟩, ?_⟩
  · apply (reesAlgebra I).sum_mem
    intro i _
    exact reesAlgebra.monomial_mem.mpr (ha i)
  · apply Subtype.ext
    change (∑ i ∈ b.val.support, monomial i (a i)).map q = b.val
    rw [Polynomial.map_sum]
    simp only [map_monomial, hqa]
    exact sum_monomial_eq b.val

theorem OMA.solution : type_of% @OMA.S_mo_281949.main := by
  intro R _ _ _ I x _
  let m := IsLocalRing.maximalIdeal R
  let q := ringQuotient x
  let f := reesMap q I
  let N := m.map (algebraMap R (reesAlgebra I))
  let P := (m.map q).map (algebraMap _ (reesAlgebra (I.map q)))
  have hc : P = N.map f := by
    dsimp [P, N]
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro r
    apply Subtype.ext
    change (C (q r) : (R ⧸ Ideal.span ({x} : Set R))[X]) = (C r).map q
    simp
  have h : N ≤ P.comap f := hc ▸ Ideal.le_comap_map
  let g := Ideal.quotientMap P f h
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨v, rfl⟩ := reesMap_surjective q Ideal.Quotient.mk_surjective I u
    exact ⟨Ideal.Quotient.mk N v, rfl⟩
  exact ⟨⟨g, hg⟩, ringKrullDim_le_of_surjective g hg⟩
