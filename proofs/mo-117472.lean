import OMAStatements.S_mo_117472
import Mathlib

open OMA.S_mo_117472

open CategoryTheory CategoryTheory.Limits

private theorem exact_positive (start : Bool) (n : ℕ) : (rowComplex start).ExactAt (n + 1) := by
  apply ((rowComplex start).exactAt_iff' (i := n + 2) (j := n + 1) (k := n)
    ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)).mpr
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change LinearMap.range ((rowComplex start).d (n + 2) (n + 1)).hom =
    LinearMap.ker ((rowComplex start).d (n + 1) n).hom
  have hp : (n + 1) % 2 = 0 ↔ ¬ n % 2 = 0 := by omega
  cases start <;> by_cases hn : n % 2 = 0 <;>
    simp [rowComplex, ChainComplex.of.d, alternatingDifferential, hp, hn,
      ModuleCat.hom_id, ModuleCat.hom_zero] <;>
    first
    | change (LinearMap.id : ℚ →ₗ[ℚ] ℚ).range = (0 : ℚ →ₗ[ℚ] ℚ).ker
      simp
    | change (0 : ℚ →ₗ[ℚ] ℚ).range = (LinearMap.id : ℚ →ₗ[ℚ] ℚ).ker
      simp

private theorem exact_zero : (rowComplex true).ExactAt 0 := by
  apply ((rowComplex true).exactAt_iff' (i := 1) (j := 0) (k := 0)
    ((ComplexShape.down ℕ).prev_eq' rfl)
    ((ComplexShape.down ℕ).next_eq_self' _ (by intro k hk; change k + 1 = 0 at hk; omega))).mpr
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change LinearMap.range ((rowComplex true).d 1 0).hom =
    LinearMap.ker ((rowComplex true).d 0 0).hom
  simp [rowComplex, alternatingDifferential, ChainComplex.of.d]
  change (LinearMap.id : ℚ →ₗ[ℚ] ℚ).range = (0 : ℚ →ₗ[ℚ] ℚ).ker
  simp

theorem OMA.solution : type_of% @OMA.S_mo_117472.main := by
  refine ⟨?_, ?_, fun n => (exact_positive false n).isZero_homology, ?_⟩
  · intro n
    refine ⟨rfl, ?_⟩
    let u : RationalLine ≅ RationalLine :=
      { hom := (2 : ℚ) • 𝟙 _
        inv := (1 / 2 : ℚ) • 𝟙 _
        hom_inv_id := by norm_num [Linear.comp_smul, Linear.smul_comp, smul_smul]
        inv_hom_id := by norm_num [Linear.comp_smul, Linear.smul_comp, smul_smul] }
    exact u.isIso_hom
  · intro n
    cases n with
    | zero => exact exact_zero.isZero_homology
    | succ n => exact (exact_positive true n).isZero_homology
  · let K := rowComplex false
    have hz : K.d 1 0 = 0 := by
      simp [K, rowComplex, ChainComplex.of.d, alternatingDifferential]
      rfl
    let e : K.homology 0 ≅ RationalLine :=
      (K.isoHomologyπ 1 0 ((ComplexShape.down ℕ).prev_eq' rfl) hz).symm ≪≫ K.cycles₀Iso
    refine ⟨e, ?_⟩
    change ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ 0).map
      (doubleMap false)) ≫ e.hom = _
    have hm :
        (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 0).map
          (doubleMap false) = (2 : ℚ) • 𝟙 (K.sc 0) := by
      ext <;> rfl
    rw [hm, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
    change ((2 : ℚ) • 𝟙 (K.homology 0)) ≫ e.hom = _
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
