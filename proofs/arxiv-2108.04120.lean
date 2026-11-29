import OMAStatements.S_arxiv_2108_04120

open Matrix ComplexOrder OMA.S_arxiv_2108_04120

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_04120.main := by
  intro d U hU
  refine ⟨⟨Matrix.PosDef.one, by simpa using hU⟩, ?_, ?_, ?_⟩
  · rintro H K ⟨hpH, hH⟩ ⟨hpK, hK⟩
    exact ⟨hpH.add hpK, by rw [Matrix.mul_add, Matrix.add_mul, hH, hK]⟩
  · rintro t H ht ⟨hpH, hH⟩
    exact ⟨hpH.smul ht, by rw [Matrix.mul_smul, Matrix.smul_mul, hH]⟩
  · rintro H G ⟨hpH, _⟩ hG
    exact hpH.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hG)
