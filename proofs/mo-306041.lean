import OMAStatements.S_mo_306041
import Mathlib

open OMA.S_mo_306041 Polynomial
open HahnSeries hiding C
open scoped LaurentSeries RatFunc PowerSeries

private lemma polyX {F : Type} [Field F] :
    algebraMap F[X] F⸨X⸩ (X : F[X]) = single 1 (1 : F) := by
  rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) F⸨X⸩, RatFunc.algebraMap_X]
  exact RatFunc.coe_X

private lemma baseC {F : Type} [Field F] (v : F) :
    algebraMap F F⸨X⸩ v = HahnSeries.C v := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

private lemma polyC {F : Type} [Field F] (v : F) :
    algebraMap F[X] F⸨X⸩ (C v) = algebraMap F F⸨X⸩ v := by
  rw [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C, baseC]

private lemma coeff_conv {F : Type} [Field F] (p : F[X]) (A : F⸨X⸩) (k : ℤ) :
    (algebraMap F[X] F⸨X⸩ p * A).coeff k = convolution p A k := by
  classical
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, polyC, polyX, Finset.sum_mul, HahnSeries.coeff_sum, convolution]
  apply Finset.sum_congr rfl
  intro i _
  rw [← RatFunc.single_one_eq_pow, baseC, HahnSeries.C_apply, single_mul_single]
  simp [coeff_single_mul]

private lemma cancel_denominator {K : Type} [Field K] (a b c d : K) (hc : c ≠ 0) :
    a * b * d = a * (b / c) * (c * d) := by
  calc
    _ = a * (b / c * c) * d := by rw [div_mul_cancel₀ b hc]
    _ = _ := by ring

private lemma transform_eval {F : Type} [Field F]
    (n : ℕ) (a b c d : F) (p : F[X]) (hp : p.natDegree ≤ n)
    (t : F⸨X⸩) (ht : t = single 1 1)
    (h : algebraMap F F⸨X⸩ c * t + algebraMap F F⸨X⸩ d ≠ 0) :
    let u := algebraMap F F⸨X⸩ a * t + algebraMap F F⸨X⸩ b
    let v := algebraMap F F⸨X⸩ c * t + algebraMap F F⸨X⸩ d
    algebraMap F[X] F⸨X⸩ (transform n a b c d p) =
      p.eval₂ (algebraMap F _) (u / v) * v ^ n := by
  dsimp only
  rw [eval₂_eq_sum, sum_def, Finset.sum_mul, transform, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hn : i ≤ n := (le_natDegree_of_mem_supp i hi).trans hp
  simp only [map_mul, map_pow, map_add, polyC, polyX, ← ht, div_pow]
  have hpow : (algebraMap F F⸨X⸩ c * t + algebraMap F F⸨X⸩ d) ^ n =
      (algebraMap F F⸨X⸩ c * t + algebraMap F F⸨X⸩ d) ^ i *
      (algebraMap F F⸨X⸩ c * t + algebraMap F F⸨X⸩ d) ^ (n - i) := by
    rw [← _root_.pow_add, Nat.add_sub_of_le hn]
  rw [hpow]
  exact cancel_denominator _ _ _ _ (pow_ne_zero _ h)

theorem OMA.solution : type_of% @OMA.S_mo_306041.main := by
  intro F _ f a b c d hdet n hp hq A B
  dsimp only
  let t : F⸨X⸩ := single 1 1
  let φ : F →+* F⸨X⸩ := algebraMap F _
  let u := φ a * t + φ b
  let v := φ c * t + φ d
  let z := u / v
  let p := transform n a b c d f.num
  let q := transform n a b c d f.denom
  change q ≠ 0 ∧ ((A = (f : F⸨X⸩) ∧ B = RatFunc.eval φ z f) ↔ _)
  have ht : Transcendental F t := by
    apply transcendental_iff_injective.mpr
    have H : (aeval t : F[X] →ₐ[F] F⸨X⸩).toRingHom = algebraMap F[X] F⸨X⸩ := by
      apply Polynomial.ringHom_ext
      · intro w
        simpa using (polyC w).symm
      · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, polyX]
    change Function.Injective (aeval t : F[X] →ₐ[F] F⸨X⸩).toRingHom
    rw [H]
    exact Polynomial.algebraMap_hahnSeries_injective ℤ
  have ht' := transcendental_iff_injective.mp ht
  have hv : v ≠ 0 := by
    intro hz
    have H : aeval t (C c * X + C d) = aeval t (0 : F[X]) := by
      simpa [φ, v] using hz
    have hzero := ht' H
    have hc : c = 0 := by simpa [Polynomial.coeff_add, C_mul_X_eq_monomial] using congrArg (fun p : F[X] => p.coeff 1) hzero
    have hd : d = 0 := by simpa [Polynomial.coeff_add, C_mul_X_eq_monomial] using congrArg (fun p : F[X] => p.coeff 0) hzero
    exact hdet (by simp [hc, hd])
  have hd : φ (a * d - b * c) ≠ 0 := fun h => hdet (φ.injective (h.trans (map_zero φ).symm))
  rw [map_sub, map_mul, map_mul] at hd
  have he : (φ a - φ c * z) * v = φ a * φ d - φ b * φ c := by
    dsimp [z, u, v] at hv ⊢
    field_simp [hv]
    ring
  have hne : φ a - φ c * z ≠ 0 := by
    intro h
    exact hd (by simpa [h] using he.symm)
  have ht_z : t = (φ d * z - φ b) / (φ a - φ c * z) := by
    apply (eq_div_iff hne).mpr
    apply mul_right_cancel₀ hv
    have hzv : z * v = u := div_mul_cancel₀ _ hv
    calc
      _ = t * (φ a * v - φ c * u) := by rw [mul_assoc t, sub_mul, mul_assoc (φ c), hzv]
      _ = (φ d * u - φ b * v) := by dsimp [u, v]; ring
      _ = _ := by rw [sub_mul, mul_assoc (φ d), hzv]
  have hz : Transcendental F z := by
    intro ha
    apply ht
    rw [ht_z]
    rw [div_eq_mul_inv]
    exact ((isAlgebraic_algebraMap (A := F⸨X⸩) d).mul ha |>.sub
      (isAlgebraic_algebraMap b)).mul (((isAlgebraic_algebraMap a).sub
        ((isAlgebraic_algebraMap c).mul ha)).inv)
  have hEval : f.denom.eval₂ φ z ≠ 0 := by
    intro h
    apply f.denom_ne_zero
    exact (transcendental_iff_injective.mp hz) (by simpa [Polynomial.aeval_def, φ] using h)
  let emb := algebraMap F[X] F⸨X⸩
  have hP : emb p = f.num.eval₂ φ z * v ^ n := transform_eval n a b c d f.num hp t rfl hv
  have hQ : emb q = f.denom.eval₂ φ z * v ^ n := transform_eval n a b c d f.denom hq t rfl hv
  have hQ₀ : emb q ≠ 0 := by rw [hQ]; exact mul_ne_zero hEval (pow_ne_zero _ hv)
  refine ⟨fun h => hQ₀ (by simp [h]), ?_⟩
  have ha : (f : F⸨X⸩) = emb f.num / emb f.denom := by
    rw [← RatFunc.algebraMap_apply_div, RatFunc.num_div_denom]
  have hb : RatFunc.eval φ z f = emb p / emb q := by
    rw [hP, hQ, RatFunc.eval, mul_div_mul_right _ _ (pow_ne_zero _ hv)]
  rw [ha, hb]
  have hD₀ : emb f.denom ≠ 0 := fun h =>
    f.denom_ne_zero (Polynomial.algebraMap_hahnSeries_injective ℤ (h.trans (map_zero emb).symm))
  have eq_conv (D P : F[X]) (S : F⸨X⸩) (hD : emb D ≠ 0) :
      S = emb P / emb D ↔ ∀ k, convolution D S k = (emb P).coeff k := by
    rw [eq_div_iff hD, mul_comm]
    simp only [← coeff_conv]
    exact ⟨fun h k => congrArg (fun s : F⸨X⸩ => s.coeff k) h, fun h => HahnSeries.ext (funext h)⟩
  exact (eq_conv f.denom f.num A hD₀).and (eq_conv q p B hQ₀)
