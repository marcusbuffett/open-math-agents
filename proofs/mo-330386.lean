import OMAStatements.S_mo_330386

open OMA.S_mo_330386
open scoped BigOperators

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_330386.main := by
  classical
  intro n A hA
  choose v hv using fun j : Fin 3 => hA (Pi.single j 1)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun p : Fin 3 × Fin n => v p.1 p.2)
  choose z hz using hd
  let B : Matrix (Fin n) (Fin 3) ℤ := fun i j => z (j, i)
  have hd0 : (d : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  have hB : A * B = (d : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    apply Matrix.ext
    intro i j
    apply Rat.intCast_injective
    have h := congrFun (hv j) i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h
    change ((∑ k, A i k * z (j, k) : ℤ) : ℚ) =
      (((d : ℤ) * (1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℤ) : ℚ)
    simp only [Int.cast_sum, Int.cast_mul]
    have hscale (k : Fin n) : (z (j, k) : ℚ) = (d : ℤ) * v j k := by
      simpa [Algebra.smul_def] using hz (j, k)
    simp_rw [hscale, mul_left_comm _ (↑(d : ℤ) : ℚ), ← Finset.mul_sum, h]
    by_cases hji : j = i
    · subst j
      simp
    · simp [Ne.symm hji]
  refine ⟨Int.natAbs d, fun q _ hq => ?_⟩
  let A' := A.map (Int.castRingHom (ZMod q))
  let B' := B.map (Int.castRingHom (ZMod q))
  let D : ZMod q := (d : ℤ)
  have hD : D ≠ 0 := by
    intro hz
    have hle := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz) hd0
    exact (not_le_of_gt hq) (by simpa using hle)
  have hAB : A' * B' = D • (1 : Matrix (Fin 3) (Fin 3) (ZMod q)) := by
    rw [show A' * B' = (A * B).map (Int.castRingHom (ZMod q)) from
      (Matrix.map_mul (f := Int.castRingHom (ZMod q))).symm, hB]
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    by_cases e : i = j <;> simp [D, Matrix.one_apply, e]
  unfold completeSum
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ha).2
  let L : (Fin n → ZMod q) →+ ZMod q :=
    { toFun := fun h => a ⬝ᵥ (A' *ᵥ h)
      map_zero' := by simp
      map_add' := fun h k => by simp [Matrix.mulVec_add, dotProduct_add] }
  change ∑ h, (ZMod.stdAddChar.compAddMonoidHom L) h = 0
  apply AddChar.sum_eq_zero_of_ne_one
  intro he
  have heq := DFunLike.congr_fun he (B' *ᵥ b)
  have hL : L (B' *ᵥ b) = D := by
    change a ⬝ᵥ (A' *ᵥ (B' *ᵥ b)) = D
    rw [Matrix.mulVec_mulVec, hAB, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, hb, smul_eq_mul, mul_one]
  change ZMod.stdAddChar (L (B' *ᵥ b)) = 1 at heq
  rw [hL, ← (ZMod.stdAddChar (N := q)).map_zero_eq_one] at heq
  exact hD (ZMod.injective_stdAddChar heq)
