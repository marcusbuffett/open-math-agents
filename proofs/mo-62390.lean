import OMAStatements.S_mo_62390

open OMA.S_mo_62390 Complex
open scoped Matrix

private noncomputable def diagonalIndicator (p : Ix 2) : ℂ :=
  if p.1 = p.2 then 1 else 0

private noncomputable def counterGram : Matrix (Ix 2) (Ix 2) ℂ :=
  fun p q => (if p = q then 1 else 0) - (1 / 4) * diagonalIndicator p * diagonalIndicator q

private theorem expand (u v : Ix 2 → ℂ) :
    gram counterGram u v =
      (∑ p, star (u p) * v p) -
        (1 / 4) * star (u (0, 0) + u (1, 1)) * (v (0, 0) + v (1, 1)) := by
  simp [gram, counterGram, diagonalIndicator, mul_sub, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private theorem positive (u : Ix 2 → ℂ) (hu : u ≠ 0) : 0 < (gram counterGram u u).re := by
  rw [expand]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [map_add, sub_re, mul_re, div_re, mul_im, div_im, one_re, one_im,
    star_def, conj_re, conj_im, add_re, add_im]
  have h (p : Ix 2) : 0 ≤ normSq (u p) := normSq_nonneg _
  have hn : ∃ p, u p ≠ 0 := by
    by_contra! hh
    exact hu (funext hh)
  obtain ⟨p, hp⟩ := hn
  have hpos := normSq_pos.mpr hp
  have he (p : Ix 2) : normSq (u p) = (u p).re ^ 2 + (u p).im ^ 2 := by
    rw [normSq_apply]
    ring
  have ht : 0 < normSq (u (0, 0)) + normSq (u (0, 1)) +
      normSq (u (1, 0)) + normSq (u (1, 1)) := by
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> dsimp at hpos <;>
      linarith [h (0, 0), h (0, 1), h (1, 0), h (1, 1)]
  simp only [he] at ht
  norm_num
  nlinarith [sq_nonneg ((u (0, 0)).re - (u (1, 1)).re),
    sq_nonneg ((u (0, 0)).im - (u (1, 1)).im)]

private theorem rankOne_bound (a b c d : ℂ) :
    normSq (a * c + b * d) ≤
      normSq (a * c) + normSq (a * d) + normSq (b * c) + normSq (b * d) := by
  have h := normSq_nonneg (a * star d - b * star c)
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, star_def, conj_re, conj_im] at h ⊢
  linarith only [h]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62390.main) := by
  intro h
  have hherm : counterGram.IsHermitian := by
    ext p q
    simp [counterGram, diagonalIndicator, Matrix.conjTranspose_apply, eq_comm (a := q) (b := p)]
    split <;> split <;> simp_all <;> exact map_natCast (starRingEnd ℂ) 4
  obtain ⟨X, horth, _⟩ := h 2 counterGram hherm positive
  let u := transformed X 0
  let v := transformed X 1
  have htr (i : Fin 2) :
      transformed X i (0, 0) + transformed X i (1, 1) = 1 := by
    have ht := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i i) X.val_inv
    simpa [transformed, Matrix.mul_apply, Fin.sum_univ_two] using ht
  have hsum (p : Ix 2) : u p + v p = diagonalIndicator p := by
    have ht := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M p.2 p.1) X.inv_val
    simpa [u, v, transformed, diagonalIndicator, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, mul_comm, eq_comm (a := p.2) (b := p.1)] using ht
  have hbound : 1 ≤ ∑ p, normSq (u p) := by
    have hb := rankOne_bound (X.val 0 0) (X.val 0 1) (X.inv 0 0) (X.inv 1 0)
    have hz : X.val 0 0 * X.inv 0 0 + X.val 0 1 * X.inv 1 0 = 1 := htr 0
    rw [hz, normSq_one] at hb
    simpa [u, transformed, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using hb
  have hz : gram counterGram u v = 0 := horth 0 1 (by decide)
  rw [expand, htr 0, htr 1] at hz
  have hv (p : Ix 2) : v p = diagonalIndicator p - u p := eq_sub_of_add_eq' (hsum p)
  simp_rw [hv, mul_sub, Finset.sum_sub_distrib] at hz
  have hs : (∑ p, star (u p) * diagonalIndicator p) = 1 := by
    simp [diagonalIndicator, Fintype.sum_prod_type, Fin.sum_univ_two, ← map_add]
    exact_mod_cast congrArg star (htr 0)
  rw [hs] at hz
  have he (p : Ix 2) : (star (u p) * u p).re = normSq (u p) := by
    simp [mul_re, normSq_apply]
  have hre := congrArg Complex.re hz
  change (1 - ∑ p, star (u p) * u p - 1 / 4 * star 1 * 1).re = 0 at hre
  simp only [sub_re, one_re, star_one, mul_one] at hre
  simp only [Complex.re_sum, he] at hre
  norm_num at hre
  linarith
