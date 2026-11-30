import OMAStatements.S_mo_431352
import Mathlib

open OMA.S_mo_431352

theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  intro R G M _ _ _ _ _ _ ρ _ B hB hBli
  constructor
  · rintro ⟨A, hBA, hA, hAli, hAsp⟩
    let C := A \ B
    have hC : Stable ρ C := by
      intro g x hx
      refine ⟨hA g x hx.1, fun hn => hx.2 ?_⟩
      have hp := hB g⁻¹ (ρ g x) hn
      have he : ρ g⁻¹ (ρ g x) = x := by
        change ((ρ g⁻¹ * ρ g) x) = x
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      exact he ▸ hp
    have hdis : Disjoint B C := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
    have hunion : B ∪ C = A := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hBA hx
        · exact hx.1
      · intro hx
        by_cases hb : x ∈ B
        · exact Or.inl hb
        · exact Or.inr ⟨hx, hb⟩
    have hp := (linearIndepOn_id_union_iff (R := R) hdis).mp (hunion.symm ▸ hAli)
    refine ⟨Submodule.span R C, C, ⟨hp.2.2, ?_⟩, hC, hp.2.1, rfl⟩
    rw [codisjoint_iff, ← Submodule.span_union, hunion, hAsp]
  · rintro ⟨N, C, hcompl, hC, hCli, hCsp⟩
    refine ⟨B ∪ C, Set.subset_union_left, ?_, ?_, ?_⟩
    · rintro g x (hx | hx)
      · exact Or.inl (hB g x hx)
      · exact Or.inr (hC g x hx)
    · exact hBli.id_union hCli (hCsp.symm ▸ hcompl.disjoint)
    · rw [Submodule.span_union, hCsp, hcompl.sup_eq_top]
