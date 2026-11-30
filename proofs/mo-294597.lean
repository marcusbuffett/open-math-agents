import OMAStatements.S_mo_294597
import Mathlib

open OMA.S_mo_294597

open scoped CStarAlgebra ComplexOrder Matrix

private theorem sqrt_orthogonal {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {x y : B} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * y = 0) :
    CFC.sqrt x * CFC.sqrt y = 0 := by
  have hxs := (CFC.sqrt_nonneg x).star_eq
  have hys := (CFC.sqrt_nonneg y).star_eq
  have h : CFC.sqrt x * y = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul, hy.star_eq, hxs, mul_assoc y, ← mul_assoc (CFC.sqrt x),
      CFC.sqrt_mul_sqrt_self x hx, hxy, mul_zero]
  apply (CStarRing.mul_star_self_eq_zero_iff _).mp
  rw [star_mul, hys, hxs, ← mul_assoc, mul_assoc (CFC.sqrt x),
    CFC.sqrt_mul_sqrt_self y hy, h, zero_mul]

private noncomputable def meanLinear : (ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun x := (x.1 + x.2) / 2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

private noncomputable def meanMap : (ℂ × ℂ) →CP ℂ where
  toLinearMap := meanLinear
  map_cstarMatrix_nonneg' k M hM := by
    let f : (ℂ × ℂ) →CP ℂ := CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
      (NonUnitalStarAlgHom.fst ℂ ℂ ℂ)
    let g : (ℂ × ℂ) →CP ℂ := CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
      (NonUnitalStarAlgHom.snd ℂ ℂ ℂ)
    have hf := f.map_cstarMatrix_nonneg M hM
    have hg := g.map_cstarMatrix_nonneg M hM
    have hadd := add_nonneg hf hg
    have hs := smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hadd
    have hm : M.map meanLinear = (1 / 2 : ℝ) • (M.map f + M.map g) := by
      ext i j
      change ((M i j).1 + (M i j).2) / 2 = (1 / 2 : ℝ) • ((M i j).1 + (M i j).2)
      rw [Complex.real_smul]
      push_cast
      ring
    rwa [hm]

theorem OMA.solution : type_of% @OMA.S_mo_294597.main := by
  constructor
  · intro A B _ _ _ _ _ _ φ
    constructor
    · intro m n X Y
      ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
    · intro hφ a b ha hb hab
      have ha' : 0 ≤ φ a := map_nonneg φ ha
      have hb' : 0 ≤ φ b := map_nonneg φ hb
      have h := sqrt_orthogonal ha' hb' (hφ a b ha hb hab)
      have h' : CFC.sqrt (φ b) * CFC.sqrt (φ a) = 0 := by
        simpa only [star_mul, (CFC.sqrt_nonneg (φ a)).star_eq,
          (CFC.sqrt_nonneg (φ b)).star_eq, star_zero] using congrArg star h
      refine ⟨!![CFC.sqrt (φ a), CFC.sqrt (φ b)], ?_, ?_⟩
      · ext i j
        fin_cases i
        fin_cases j
        simp [Matrix.mul_apply, Fin.sum_univ_two, (CFC.sqrt_nonneg (φ a)).star_eq,
          (CFC.sqrt_nonneg (φ b)).star_eq, CFC.sqrt_mul_sqrt_self, ha', hb', map_add]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, (CFC.sqrt_nonneg (φ a)).star_eq,
            (CFC.sqrt_nonneg (φ b)).star_eq, CFC.sqrt_mul_sqrt_self, ha', hb', h, h']
  · refine ⟨meanMap, ?_, ?_⟩
    · intro x
      change ‖(x.1 + x.2) / 2‖ ≤ ‖x‖
      rw [norm_div]
      norm_num
      have h := norm_add_le x.1 x.2
      rw [Prod.norm_def]
      exact (div_le_iff₀ (by norm_num)).2 (by
        linarith [le_max_left ‖x.1‖ ‖x.2‖, le_max_right ‖x.1‖ ‖x.2‖])
    · intro h
      have ha : (0 : ℂ × ℂ) ≤ (1, 0) := by
        change (0 : ℂ) ≤ 1 ∧ (0 : ℂ) ≤ 0
        norm_num [Complex.nonneg_iff]
      have hb : (0 : ℂ × ℂ) ≤ (0, 1) := by
        change (0 : ℂ) ≤ 0 ∧ (0 : ℂ) ≤ 1
        norm_num [Complex.nonneg_iff]
      have h' := h (1, 0) (0, 1) ha hb (by simp)
      change ((1 + 0) / 2 : ℂ) * ((0 + 1) / 2) = 0 at h'
      norm_num at h'
