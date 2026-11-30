import OMAStatements.S_mo_78777
import Mathlib

open OMA.S_mo_78777

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_78777.main := by
  classical
  intro p
  let Z := zeroLocus ℂ (swappedIdeal p)
  let u (z : Fin 2 → ℂ) := (z 0 + z 1) / 2
  let v (z : Fin 2 → ℂ) := (z 0 - z 1) / (2 * Complex.I)
  have hu (z : Fin 2 → ℂ) : eval z symmetricCoordinate = u z := by
    simp [symmetricCoordinate, u, div_eq_mul_inv, mul_comm]
  have hv (z : Fin 2 → ℂ) : eval z antisymmetricCoordinate = v z := by
    simp [antisymmetricCoordinate, v, div_eq_mul_inv, mul_comm]
  have cert (q : MvPolynomial (Fin 2) ℂ) (s : Finset ℝ) :
      realFactorProduct q s ∈ (swappedIdeal p).radical ↔
        ∀ z ∈ Z, ∃ r ∈ s, eval z q = (r : ℂ) := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (swappedIdeal p), mem_vanishingIdeal_iff]
    simp [realFactorProduct, Finset.prod_eq_zero_iff, sub_eq_zero, Z]
  simp only [cert, hu, hv]
  constructor
  · rintro ⟨hfin, hconj⟩
    refine ⟨hfin.toFinset.image (fun z => (u z).re),
      hfin.toFinset.image (fun z => (v z).re), ?_, ?_⟩
    · intro z hz
      refine ⟨(u z).re, Finset.mem_image.mpr ⟨z, hfin.mem_toFinset.mpr hz, rfl⟩, ?_⟩
      dsimp [u]
      rw [hconj z hz]
      apply Complex.ext <;> simp
    · intro z hz
      refine ⟨(v z).re, Finset.mem_image.mpr ⟨z, hfin.mem_toFinset.mpr hz, rfl⟩, ?_⟩
      dsimp [v]
      rw [hconj z hz]
      apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> ring
  · rintro ⟨s, t, hs, ht⟩
    have rec₀ (z : Fin 2 → ℂ) : z 0 = u z + Complex.I * v z := by
      dsimp [u, v]
      field_simp [Complex.I_ne_zero]
      ring
    have rec₁ (z : Fin 2 → ℂ) : z 1 = u z - Complex.I * v z := by
      dsimp [u, v]
      field_simp [Complex.I_ne_zero]
      ring
    refine ⟨?_, ?_⟩
    · apply ((s.finite_toSet.prod t.finite_toSet).image
        (fun r : ℝ × ℝ => ![(r.1 : ℂ) + Complex.I * r.2, (r.1 : ℂ) - Complex.I * r.2])).subset
      intro z hz
      obtain ⟨r, hr, hzr⟩ := hs z hz
      obtain ⟨w, hw, hzw⟩ := ht z hz
      refine ⟨(r, w), ⟨hr, hw⟩, ?_⟩
      funext i
      fin_cases i <;> simp [rec₀ z, rec₁ z, hzr, hzw]
    · intro z hz
      obtain ⟨r, _, hzr⟩ := hs z hz
      obtain ⟨w, _, hzw⟩ := ht z hz
      rw [rec₀ z, rec₁ z, hzr, hzw]
      simp
