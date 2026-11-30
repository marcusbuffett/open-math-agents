import OMAStatements.S_mo_78416
import Mathlib

open OMA.S_mo_78416

theorem OMA.solution : type_of% @OMA.S_mo_78416.main := by
  classical
  intro n G _ _ _ _ ρ _ _ P _ _ _
  let E := EuclideanSpace ℂ (Fin n × Fin n)
  let v : G → E := coordinates n ∘ orbit ρ P
  have hdim : Module.finrank ℂ E = n * n := by
    simp [E]
  have hspan :
      Submodule.span ℂ (Set.range (orbit ρ P)) = ⊤ ↔
        Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [← Submodule.map_eq_top_iff (e := coordinates n), Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hspan]
  constructor
  · intro hv
    obtain ⟨κ, a, _, ha, hl⟩ := exists_linearIndependent' ℂ v
    have htop : Submodule.span ℂ (Set.range (v ∘ a)) = ⊤ := ha.trans hv
    let b : Module.Basis κ ℂ E := Module.Basis.mk hl htop.ge
    let : Finite κ := Module.Finite.finite_basis b
    let : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card κ = n * n := (Module.finrank_eq_card_basis b).symm.trans hdim
    let e : Fin (n * n) ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
    exact ⟨a ∘ e, Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hl.comp e e.injective)⟩
  · rintro ⟨g, h⟩
    have hli : LinearIndependent ℂ (v ∘ g) :=
      Matrix.det_gram_ne_zero_iff_linearIndependent.mp h
    have htop := hli.span_eq_top_of_card_eq_finrank' (by simpa using hdim.symm)
    exact top_unique (htop ▸ Submodule.span_mono (Set.range_comp_subset_range g v))
