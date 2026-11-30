import OMAStatements.S_mo_322251

open OMA.S_mo_322251
open scoped BigOperators

open Matrix Module

private theorem extend_isotropic {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : A.IsSymm)
    (U : Submodule K (Fin n → K)) (hU : Isotropic A U) (v : Fin n → K)
    (hv : CanAdjoin A U v) :
    Isotropic A (U ⊔ Submodule.span K {v}) ∧ U < U ⊔ Submodule.span K {v} := by
  have hs := Matrix.isSymm_toBilin'_iff_isSymm.mpr hA
  constructor
  · intro x hx y hy
    obtain ⟨x', hx', dx, hdx, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y', hy', dy, hdy, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hdx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hdy
    have h₁ := hU x' hx' y' hy'
    have h₂ := hv.2.2 x' hx'
    have h₃ := (hs.eq v y').trans (hv.2.2 y' hy')
    simp [map_add, map_smul, h₁, h₂, h₃, hv.2.1]
  · refine lt_of_le_not_ge le_sup_left (fun h => hv.1 (h ?_))
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)

private theorem greedy_is_optimal {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K)
    (U W : Submodule K (Fin n → K)) (hW : Isotropic A W)
    (hstop : ¬ ∃ v, CanAdjoin A U v) :
    finrank K W ≤ finrank K U := by
  let L : U →ₗ[K] Dual K W := W.subtype.dualMap.comp (LinearMap.comp A.toBilin' U.subtype)
  let I := U ⊓ W
  let J := L.range.dualCoannihilator
  let i : I →ₗ[K] L.ker := (Submodule.inclusion (inf_le_left : I ≤ U)).codRestrict _ (by
    intro x
    apply LinearMap.mem_ker.mpr
    ext y
    exact hW _ x.property.2 _ y.property)
  have hi : Function.Injective i := fun x y hxy => Subtype.ext
    (congrArg (fun z : L.ker => ((z : U) : Fin n → K)) hxy)
  have hJ (x : J) : ((x : W) : Fin n → K) ∈ U := by
    by_contra hx
    apply hstop
    refine ⟨_, hx, hW _ (x : W).property _ (x : W).property, ?_⟩
    intro y hy
    exact (Submodule.mem_dualCoannihilator _).mp x.property (L ⟨y, hy⟩) ⟨⟨y, hy⟩, rfl⟩
  let j : J →ₗ[K] I := (W.subtype.comp J.subtype).codRestrict _ (fun x => ⟨hJ x, (x : W).property⟩)
  have hj : Function.Injective j := fun x y hxy => Subtype.ext (Subtype.ext
    (congrArg (fun z : I => (z : Fin n → K)) hxy))
  have h₁ := LinearMap.finrank_range_add_finrank_ker L
  have h₂ := Subspace.finrank_add_finrank_dualCoannihilator_eq L.range
  have h₃ := LinearMap.finrank_le_finrank_of_injective hi
  have h₄ := LinearMap.finrank_le_finrank_of_injective hj
  change finrank K L.range + finrank K J = finrank K W at h₂
  omega

theorem OMA.solution : type_of% @OMA.S_mo_322251.main := by
  intro K _ _ _ n A hA
  refine ⟨extend_isotropic A hA, fun U _ h W hw => greedy_is_optimal A U W hw h, ?_⟩
  let E : (Fin n → K) →ₗ[K] (Fin n → K) := A.mulVecLin
  have rank_nullity : A.rank + finrank K E.ker = n := by
    simpa [E, Matrix.rank] using LinearMap.finrank_range_add_finrank_ker E
  let : Fintype E.ker := Fintype.ofFinite _
  have count_ker :
      (Finset.univ.filter (fun v : Fin n → K => A *ᵥ v = 0)).card = Fintype.card E.ker := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.refl _)
  rw [count_ker, Module.card_eq_pow_finrank (K := K) (V := E.ker), Nat.log_pow Fintype.one_lt_card]
  omega
