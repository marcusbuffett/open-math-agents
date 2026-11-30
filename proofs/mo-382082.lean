import OMAStatements.S_mo_382082
import Mathlib

open OMA.S_mo_382082

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory DerivedCategory

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_382082.main := by
  intro he
  obtain ⟨F, hShift, hTri, ⟨e⟩⟩ := he
  let unit : Modules := ModuleCat.of ℤ ℤ
  let two : unit ⟶ unit := ModuleCat.ofHom (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  have : Mono two := (ModuleCat.mono_iff_injective two).mpr (by
    intro a b hab
    change (2 : ℤ) * a = (2 : ℤ) * b at hab
    change (a : ℤ) = b
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hab)
  let S := ShortComplex.cokernelSequence two
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.cokernelSequence_exact two) (show Mono two from inferInstance)
    (show Epi (cokernel.π two) from inferInstance)
  let T := F.mapTriangle.obj hS.singleTriangle
  have hT : T ∈ distTriang _ := F.map_distinguished _ hS.singleTriangle_distinguished
  let Hm := homologyFunctor Modules (-1)
  let H₀ := homologyFunctor Modules 0
  have hz : IsZero (Hm.obj T.obj₃) := by
    have hs := isZero_of_isGE
      ((singleFunctor Modules 0).obj (torsionTensor.obj S.X₃)) 0 (-1) (by norm_num)
    exact hs.of_iso (Hm.mapIso (e.app S.X₃))
  have hMono : Mono (H₀.map T.mor₁) :=
    (HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0 (by norm_num)).mpr
      (hz.eq_of_src _ _)
  let e₀ : (singleFunctor Modules 0 ⋙ F) ⋙ H₀ ≅ torsionTensor :=
    Functor.isoWhiskerRight e H₀ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (singleFunctorCompHomologyFunctorIso Modules 0) ≪≫
      torsionTensor.rightUnitor
  have hmt : Mono (((singleFunctor Modules 0 ⋙ F) ⋙ H₀).map two) := hMono
  have hm : Mono (torsionTensor.map two) := by
    have hn := e₀.hom.naturality two
    have : Mono (e₀.hom.app unit ≫ torsionTensor.map two) := by
      rw [← hn]
      infer_instance
    have hi : Mono (e₀.inv.app unit ≫ (e₀.hom.app unit ≫ torsionTensor.map two)) :=
      inferInstance
    simpa using hi
  have hzero : torsionTensor.map two = 0 := by
    change ModuleCat.of ℤ (ZMod 2) ◁ two = 0
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_whiskerLeft, ModuleCat.hom_zero]
    apply TensorProduct.ext'
    intro a b
    rw [LinearMap.lTensor_tmul, LinearMap.zero_apply]
    change a ⊗ₜ[ℤ] ((2 : ℤ) • b) = 0
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    have ha : (2 : ℤ) • a = 0 := by
      change (2 : ℤ) • (a : ZMod 2) = 0
      rw [zsmul_eq_mul]
      change (2 : ZMod 2) * a = 0
      rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]
    simp [ha]
  have : Mono (0 : torsionTensor.obj unit ⟶ torsionTensor.obj unit) := hzero ▸ hm
  have hz' := (IsZero.of_mono_zero (torsionTensor.obj unit) (torsionTensor.obj unit)).of_iso
    (ρ_ (ModuleCat.of ℤ (ZMod 2))).symm
  have hh := congrArg (fun g : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) => g 1)
    (hz'.eq_of_src (𝟙 _) 0)
  exact one_ne_zero hh
