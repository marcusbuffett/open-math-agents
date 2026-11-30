import OMAStatements.S_mo_148960

open OMA.S_mo_148960 NumberField
open scoped TensorProduct ComplexConjugate

private noncomputable def F : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {Real.sqrt 2}

private theorem integral_sqrt : IsIntegral ℚ (Real.sqrt 2) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.monic_X_pow_sub_C 2 two_ne_zero, ?_⟩
  simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private noncomputable def hodge : ℤ → Submodule ℂ (ℂ ⊗[ℚ] F) :=
  fun p => if p = 1 then ⊤ else ⊥

private theorem hodge_ok : HodgeDecomposition F 2 hodge := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    by_cases hp : p = 1
    · subst p
      have he : (⨆ (q : ℤ) (_ : q ≠ 1), hodge q) = ⊥ := by
        simp +contextual [hodge]
      simp [he]
    · simp [hodge, hp]
  · apply top_unique
    rw [← show hodge 1 = ⊤ by simp [hodge]]
    exact le_iSup hodge 1
  · intro p z
    by_cases hp : p = 1
    · subst p
      norm_num [hodge]
    · have hp' : (2 : ℤ) - p ≠ 1 := by omega
      simp only [hodge, if_neg hp, if_neg hp', Submodule.mem_bot]
      constructor
      · rintro rfl
        exact map_zero _
      · intro hz
        have hsq (z : ℂ ⊗[ℚ] F) : conjugation F (conjugation F z) = z := by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul x y => simp [conjugation]
          | add x y hx hy => simp [map_add, hx, hy]
        rw [← hsq z, hz, map_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_148960.main) := by
  intro h
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional integral_sqrt
  let : NumberField F := ⟨⟩
  let ρ : F →+* Module.End ℚ F := (Algebra.lmul ℚ F).toRingHom
  have hρ : Function.Injective ρ := RingHom.injective ρ
  have hpres (a : F) (p : ℤ) (z : ℂ ⊗[ℚ] F) (hz : z ∈ hodge p) :
      TensorProduct.map LinearMap.id (ρ a) z ∈ hodge p := by
    by_cases hp : p = 1
    · simp [hodge, hp]
    · simp [hodge, hp] at hz
      simp [hodge, hp, hz]
  let : IsCMField F := h F F 2 hodge ρ hodge_ok hρ hpres rfl
  let φ : F →+* ℂ := Complex.ofRealHom.comp F.subtype
  exact IsTotallyComplex.complexEmbedding_not_isReal φ (by
    rw [ComplexEmbedding.isReal_iff]
    ext x
    simp [φ])
