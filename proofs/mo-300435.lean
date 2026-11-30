import OMAStatements.S_mo_300435
import Mathlib

open OMA.S_mo_300435 Complex IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_300435.main := by
  intro n k hn _ ζ hζ a σ α hreal
  let _ : NeZero n := ⟨hn.ne'⟩
  let z := generator ζ
  have hz : z ^ n = 1 := Subtype.ext hζ
  have hσz : (↑(σ z) : ℂ) ^ n = 1 := by
    have := congrArg σ hz
    exact_mod_cast (by simpa using this : σ z ^ n = 1)
  have isoConj {w : ℂ} (hw : w ^ n = 1) : (starRingEnd ℂ) w = w⁻¹ := by
    have hnorm := Complex.norm_eq_one_of_pow_eq_one hw hn.ne'
    rw [Complex.inv_def, ← Complex.sq_norm, hnorm]
    simp
  let β : ℚ⟮ζ⟯ := ∑ i ∈ Finset.Icc 1 k, (a i : ℚ⟮ζ⟯) * z⁻¹ ^ i
  have hβ : (starRingEnd ℂ) (α : ℂ) = (β : ℂ) := by
    simp [α, β, z, generator, map_sum, isoConj hζ]
  have hβα : β = α := Subtype.ext (hβ.symm.trans (Complex.conj_eq_iff_im.mpr hreal))
  have heval (w : ℂ) (hw : w ^ n = 1) :
      ∃ j < n, w = rootAt n j ∧
        (∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * w ^ i).re = cosineSum n k j a := by
    obtain ⟨j, hj, heq⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one hw
    have hroot : w = rootAt n j := by
      rw [← heq, ← Complex.exp_nat_mul, rootAt]
      congr 1
      ring
    refine ⟨j, hj, hroot, ?_⟩
    rw [hroot, cosineSum]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
      zero_mul, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [rootAt, ← Complex.exp_nat_mul]
    have he : (i : ℂ) * (2 * Real.pi * Complex.I * (j / (n : ℂ))) =
        ((2 * Real.pi * (j : ℝ) * i / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [he, Complex.exp_ofReal_mul_I_re]
  obtain ⟨j, hj, hroot, hsum⟩ := heval ζ hζ
  obtain ⟨j', hj', hroot', hsum'⟩ := heval (↑(σ z) : ℂ) hσz
  refine ⟨Complex.conj_eq_iff_im.mp ?_, j, hj, j', hj', hroot, hroot', ?_, ?_⟩
  · calc
      (starRingEnd ℂ) (↑(σ α) : ℂ) = (↑(σ β) : ℂ) := by
        simp [α, β, z, map_sum, isoConj hσz]
      _ = _ := by rw [hβα]
  · simpa [α, generator, map_sum] using hsum
  · simpa [α, z, map_sum] using hsum'
