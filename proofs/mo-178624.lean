import OMAStatements.S_mo_178624

open OMA.S_mo_178624
open scoped BigOperators

open DirectSum

theorem OMA.solution : type_of% @OMA.S_mo_178624.main := by
  intro A _ 𝒜 _
  let π := GradedRing.projZeroRingHom' 𝒜
  letI : Module A (𝒜 0) := Module.compHom (𝒜 0) π
  have hπ : Function.Surjective π := GradedRing.projZeroRingHom'_surjective 𝒜
  refine ⟨?_, ⟨RingCon.quotientKerEquivOfSurjective π hπ, fun a => rfl⟩, ?_⟩
  · intro i a hi ha b
    change π a * b = 0
    have hzero : π a = 0 := by
      apply Subtype.ext
      simp [π, GradedRing.projZeroRingHom_apply, decompose_of_mem_ne 𝒜 ha (ne_of_gt hi)]
    rw [hzero, zero_mul]
  · have : RingHomSurjective π := ⟨hπ⟩
    let e : (𝒜 0) →ₛₗ[π] (𝒜 0) :=
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.isSemisimpleModule_iff_of_bijective Function.bijective_id
