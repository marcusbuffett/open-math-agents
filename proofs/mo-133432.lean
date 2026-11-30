import OMAStatements.S_mo_133432
import Mathlib

open Matrix OMA.S_mo_133432
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_133432.main := by
  have affine (a b : ℂ) : HasDerivAt (fun t : ℂ => a + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a
  have det_diff {ι : Type} [Fintype ι] [DecidableEq ι] (A H : Matrix ι ι ℂ) :
      HasDerivAt (fun t : ℂ => (A + t • H).det) (minorDifferential A H) 0 := by
    simp only [minorDifferential, Matrix.det_apply']
    apply HasDerivAt.fun_sum
    intro σ _
    have prod_diff := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i (_ : i ∈ Finset.univ) => affine (A (σ i) i) (H (σ i) i))
    simpa only [Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] using
      prod_diff.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  refine ⟨?_, ?_, ?_⟩
  · intro n A H k hk
    have hcard : k ≤ Fintype.card (Fin n) := by simpa using hk
    have hcoeff (t : ℂ) :
        ((A + t • H).charpoly).coeff (n - k) = (-1) ^ k *
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ((A + t • H).submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
      simpa only [Fintype.card_fin] using Matrix.charpoly_coeff_eq_sum_minors (A + t • H) k hcard
    simp_rw [hcoeff]
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro s _
    let As : Matrix s s ℂ := A.submatrix Subtype.val Subtype.val
    let Hs : Matrix s s ℂ := H.submatrix Subtype.val Subtype.val
    have heq (t : ℂ) :
        ((A + t • H).submatrix (Subtype.val : s → Fin n) Subtype.val) = As + t • Hs := by
      ext i j
      rfl
    simp_rw [heq]
    exact det_diff As Hs
  · intro r m g v w mult
    apply HasDerivAt.fun_sum
    intro j _
    let c : ℂ := (mult j : ℂ) * ∏ i, (g i : ℂ) ^ w j i
    let d : ℂ := ∑ i, (w j i : ℂ) * v i
    have hform (t : ℂ) :
        (mult j : ℂ) * ∏ i, ((g i : ℂ) * Complex.exp (t * v i)) ^ w j i =
          c * Complex.exp (t * d) := by
      simp only [c, d, Finset.mul_sum, Complex.exp_sum, mul_zpow, Finset.prod_mul_distrib, mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro i _
      rw [← Complex.exp_int_mul]
      ring_nf
    simp_rw [hform]
    have hd := (affine 0 d).cexp.const_mul c
    simpa only [zero_add, zero_mul, Complex.exp_zero, one_mul] using hd
  · intro G _ χ hχ γ g
    simp only [hχ]
    exact hasDerivAt_const _ _
