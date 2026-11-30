import OMAStatements.S_mo_245392
import Mathlib

open OMA.S_mo_245392

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_245392.main := by
  intro monoidal h
  let unitObj : Type := 𝟙_ (Type)
  obtain ⟨L₀, ⟨a₀⟩⟩ := h Empty
  have noUnit (u : unitObj) : False := by
    let f : L₀.obj PUnit ⟶ unitObj := TypeCat.ofHom (fun _ => u)
    let g := a₀.homEquiv PUnit unitObj f
    let x : Empty := (ρ_ Empty).hom (g PUnit.unit)
    exact x.elim
  obtain ⟨L₂, ⟨a₂⟩⟩ := h Bool
  let e := a₂.homEquiv PUnit unitObj
  let t : PUnit ⟶ (tensorLeft Bool).obj unitObj :=
    TypeCat.ofHom (fun _ => (ρ_ Bool).inv true)
  let f : PUnit ⟶ (tensorLeft Bool).obj unitObj :=
    TypeCat.ofHom (fun _ => (ρ_ Bool).inv false)
  have hf : e.symm t = e.symm f := by
    ext x
    exact (noUnit (e.symm t x)).elim
  have ht : t = f := e.symm.injective hf
  have he := congrArg (fun m : PUnit ⟶ (tensorLeft Bool).obj unitObj => m PUnit.unit) ht
  have hbool : true = false := (ρ_ Bool).toEquiv.symm.injective he
  cases hbool
