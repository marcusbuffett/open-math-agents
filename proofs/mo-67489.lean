import OMAStatements.S_mo_67489
import Mathlib

open OMA.S_mo_67489

open Set

theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by
  intro G X _ _ _ _ H Y hsurj hinj
  have hcont : Continuous (shrinkMap H Y) :=
    continuous_quot_lift _ (continuous_quot_mk.comp continuous_subtype_val)
  have hbij : Function.Bijective (shrinkMap H Y) := by
    constructor
    · intro p q hpq
      induction p using Quotient.inductionOn with | _ y =>
        induction q using Quotient.inductionOn with | _ z =>
          apply Quotient.sound
          apply MulAction.orbitRel_apply.mpr
          apply hinj
          exact MulAction.orbitRel_apply.mp (Quotient.exact hpq)
    · intro q
      induction q using Quotient.inductionOn with | _ x =>
        obtain ⟨y, hy⟩ := hsurj x
        exact ⟨Quotient.mk (MulAction.orbitRel H Y) y, (Quotient.sound (MulAction.orbitRel_apply.mpr hy)).symm⟩
  refine ⟨hcont, hbij, ?_⟩
  intro hyp
  let e := Equiv.ofBijective (shrinkMap H Y) hbij
  rcases hyp with hopen | ⟨hcompact, hhausdorff⟩
  · have hmap : IsOpenMap (shrinkMap H Y) := by
      intro U hU
      let q : Y → Quotient (MulAction.orbitRel H Y) := Quotient.mk (MulAction.orbitRel H Y)
      let p : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
      have hY : IsOpen (q ⁻¹' U) := hU.preimage continuous_quot_mk
      have hX : IsOpen (Subtype.val '' (q ⁻¹' U)) :=
        hopen.isOpenMap_subtype_val _ hY
      have h := isOpenMap_quotient_mk'_mul (Γ := G) (T := X) _ hX
      have heq : p '' (Subtype.val '' (q ⁻¹' U)) = shrinkMap H Y '' U := by
        rw [image_image]
        change (shrinkMap H Y ∘ q) '' (q ⁻¹' U) = _
        have hq : Function.Surjective q := Quotient.mk_surjective
        calc
          _ = shrinkMap H Y '' (q '' (q ⁻¹' U)) := (image_image _ _ _).symm
          _ = _ := by rw [hq.image_preimage]
      change IsOpen (p '' (Subtype.val '' (q ⁻¹' U))) at h
      rwa [heq] at h
    exact ⟨e.toHomeomorphOfContinuousOpen hcont hmap, rfl⟩
  · let : T2Space (Quotient (MulAction.orbitRel G X)) := hhausdorff
    let : CompactSpace Y := isCompact_iff_compactSpace.mp hcompact
    exact ⟨e.toHomeomorphOfContinuousClosed hcont hcont.isClosedMap, rfl⟩
