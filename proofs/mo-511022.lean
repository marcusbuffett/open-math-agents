import OMAStatements.S_mo_511022
import Mathlib

open OMA.S_mo_511022

open CategoryTheory MonoidalCategory

lemma no_rank_one (M : ModuleCat.{0} ℂ) :
    ¬ Nonempty (restrictComplex.obj M ≅ ModuleCat.of ℝ ℝ) := by
  rintro ⟨e⟩
  let N := restrictComplex.obj M
  let : Module ℂ N := M.isModule
  let : IsScalarTower ℝ ℂ N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let E : N ≃ₗ[ℝ] ℝ :=
    { e.hom.hom with
      invFun := e.inv
      left_inv := fun x => by
        have h := congrArg (fun f : N ⟶ N => f x) e.hom_inv_id
        exact h
      right_inv := fun x => by
        have h := congrArg (fun f : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ => f x) e.inv_hom_id
        exact h }
  have hr : Module.finrank ℝ N = 1 := by rw [E.finrank_eq, Module.finrank_self]
  have hh := Module.finrank_mul_finrank ℝ ℂ N
  rw [Complex.finrank_real_complex, hr] at hh
  omega

theorem OMA.solution : type_of% @OMA.S_mo_511022.main := by
  constructor
  · let e := Complex.equivRealProdCLM.toLinearEquiv
    exact ⟨(curriedTensor (ModuleCat.{0} ℝ)).mapIso (LinearEquiv.toModuleIso e)⟩
  · rintro ⟨F, ⟨e⟩⟩
    let M := (ModuleCat.restrictScalars (AlgHom.fst ℝ ℝ ℝ).toRingHom).obj (ModuleCat.of ℝ ℝ)
    let e' : restrictProd.obj M ≅ ModuleCat.of ℝ ℝ :=
      LinearEquiv.toModuleIso
        { toFun := fun x => x
          invFun := fun x => x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    exact no_rank_one (F.obj M) ⟨(e.app M).trans e'⟩
