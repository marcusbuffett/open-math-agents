import OMAStatements.S_mo_313707
import Mathlib

open OMA.S_mo_313707

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_313707.main := by
  intro N _ _ p hp
  let l : (LinearMap.ker t →₀ S) →ₗ[S] LinearMap.ker t :=
    Finsupp.linearCombination S id
  let j : t.ker ⊗[S] N →ₗ[S] (tensorBoundary (N := N)).ker :=
    (t.ker.subtype.rTensor N).codRestrict _ (by
      intro x
      have h : t.comp t.ker.subtype = 0 := by apply LinearMap.ext; intro z; exact z.property
      change (t.rTensor N) ((t.ker.subtype.rTensor N) x) = 0
      rw [← LinearMap.rTensor_comp_apply, h, LinearMap.rTensor_zero, LinearMap.zero_apply])
  let q : t.ker →ₗ[S] t.ker ⊗[S] N := (TensorProduct.mk S t.ker N).flip (p 1)
  have hq : Function.Surjective q := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, q.map_zero⟩
    | tmul z y =>
      obtain ⟨s, rfl⟩ := hp y
      refine ⟨s • z, ?_⟩
      change (s • z) ⊗ₜ[S] p 1 = z ⊗ₜ[S] p s
      rw [TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one]
    | add x y hx hy =>
      obtain ⟨z, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      exact ⟨z + w, q.map_add z w⟩
  have hl : Function.Surjective (l.rTensor N) :=
    LinearMap.rTensor_surjective N (fun z => ⟨Finsupp.single z 1, by simp [l]⟩)
  have hcmp : cycleComparison p = j.comp q := by
    ext z
    rfl
  let d : (LinearMap.ker t →₀ S) ⊗[S] N →ₗ[S] (tensorBoundary (N := N)).ker :=
    (tensorComplex N).moduleCatToCycles
  have hcycle : d = j.comp (l.rTensor N) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((t.ker.subtype.comp l).rTensor N) x =
      (t.ker.subtype.rTensor N) ((l.rTensor N) x)
    rw [LinearMap.rTensor_comp_apply]
  have hr : LinearMap.range (cycleComparison p) =
      LinearMap.range d := by
    rw [hcmp, hcycle, LinearMap.range_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hq, LinearMap.range_eq_top.mpr hl]
  refine ⟨?_⟩
  exact ModuleCat.cokernelIsoRangeQuotient _ ≪≫ (eqToIso (congrArg (fun K => ModuleCat.of S
    ((tensorBoundary (N := N)).ker ⧸ K)) hr)) ≪≫ (tensorComplex N).moduleCatHomologyIso.symm
