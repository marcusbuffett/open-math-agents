import OMAStatements.S_mo_468796
import Mathlib

open Algebra ArchimedeanClass

theorem OMA.solution : type_of% @OMA.S_mo_468796.main := by
  intro M _ _ _ _ hpos
  let G := GrothendieckAddGroup M
  let i : M →+ G := GrothendieckAddGroup.of
  have hi : StrictMono i := by
    intro a b hab
    change AddLocalization.mk a (0 : (⊤ : AddSubmonoid M)) < AddLocalization.mk b 0
    simpa only [AddLocalization.mk_lt_mk, AddSubmonoid.coe_zero, zero_add] using hab
  obtain ⟨f, hf, _⟩ := hahnEmbedding_isOrderedAddMonoid G
  let e := f.toAddMonoidHom.comp i
  have he : StrictMono e := ((OrderHomClass.monotone f).strictMono_of_injective hf).comp hi
  refine ⟨FiniteArchimedeanClass G, inferInstance, e, he, fun a => ?_⟩
  simpa only [e.map_zero] using he.monotone (hpos a)
