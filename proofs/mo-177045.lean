import OMAStatements.S_mo_177045
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_177045.main := by
  classical
  intro m n k l _ M R C I hdet
  let B : Matrix (Fin l) (Fin k) ℂ := M.submatrix R (C ∘ I)
  have hcol : LinearIndependent ℂ B.col :=
    (linearIndependent_cols_of_det_ne_zero hdet).comp I I.injective
  have hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range B.row)) = k := by
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols]
    simpa using finrank_span_eq_card hcol
  obtain ⟨κ, j, hj, hspan, hrows⟩ := exists_linearIndependent' ℂ B.row
  letI : Finite κ := Finite.of_injective j hj
  letI : Fintype κ := Fintype.ofFinite κ
  have hc : Fintype.card κ = k := by
    rw [← finrank_span_eq_card hrows, hspan, hdim]
  let e : Fin k ≃ κ := (Fintype.equivFinOfCardEq hc).symm
  let J : Fin k ↪ Fin l := ⟨j ∘ e, hj.comp e.injective⟩
  refine ⟨J, ?_⟩
  have hin : LinearIndependent ℂ (M.submatrix (R ∘ J) (C ∘ I)).row :=
    hrows.comp e e.injective
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hin))
