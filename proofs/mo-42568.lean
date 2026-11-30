import OMAStatements.S_mo_42568

open OreLocalization OMA.S_mo_42568
open scoped Quaternion

theorem OMA.solution : type_of% @OMA.S_mo_42568.main := by
  constructor
  · rintro R K _ _ S _ ⟨e⟩ a b
    have h : (numeratorHom (S := S) (a * b - b * a) : OreLocalization S R) = 0 := by
      apply e.injective
      let j₀ : R →+* K := e.toRingHom.comp (numeratorRingHom (S := S))
      rw [← (numeratorRingHom (S := S)).map_zero]
      change j₀ (a * b - b * a) = j₀ 0
      simp [mul_comm]
    rw [numeratorHom_apply, OreLocalization.zero_def, oreDiv_eq_iff] at h
    obtain ⟨s, t, h, hst⟩ := h
    have hst' : (s : R) = t := by simpa using hst
    exact ⟨s, by simpa [Submonoid.smul_def, hst'] using h.symm⟩
  · let R := ℝ × ℍ[ℝ]
    let j : R →+* ℝ := RingHom.fst ℝ ℍ[ℝ]
    let jc := j.comp (Subring.center R).subtype
    let m := RingHom.ker jc
    let central (x : ℝ) : Subring.center R :=
      ⟨(x, 0), Subring.mem_center_iff.mpr fun y => by
        apply Prod.ext
        · change y.1 * x = x * y.1
          exact mul_comm _ _
        · change y.2 * 0 = 0 * y.2
          simp⟩
    have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective jc (fun x => ⟨central x, rfl⟩)
    refine ⟨m, j, hm, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro r ⟨hr, h⟩
      apply isUnit_iff_ne_zero.mpr
      exact h
    · intro A _ f hf
      let e : R := (1, 0)
      have hec : OutsideCenterIdeal m e :=
        ⟨(central 1).2, by change (1 : ℝ) ≠ 0; exact one_ne_zero⟩
      have he : f e = 1 := by
        obtain ⟨u, hu⟩ := hf e hec
        have hm : f e * f e = f e := by
          rw [← map_mul]
          congr 1
          ext <;> simp [e]
        have hh := congrArg (fun v : A => (↑(u⁻¹) : A) * v) hm
        simp only [← hu, ← mul_assoc, Units.inv_mul, one_mul] at hh
        exact hu.symm.trans hh
      let g : ℝ →+* A :=
        { toFun := fun x => f (x, 0)
          map_one' := he
          map_zero' := f.map_zero
          map_add' := fun x y => by rw [← f.map_add]; congr 1; ext <;> simp
          map_mul' := fun x y => by rw [← f.map_mul]; congr 1; ext <;> simp }
      have hgj : g.comp j = f := by
        ext r
        change f (r.1, 0) = f r
        have hr : e * r = (r.1, 0) := by
          apply Prod.ext
          · exact one_mul r.1
          · exact zero_mul r.2
        rw [← hr, map_mul, he, one_mul]
      refine ⟨g, hgj, fun g' hg' => ?_⟩
      ext x
      exact DFunLike.congr_fun hg' (x, 0)
    · rintro ⟨a, b⟩
      refine ⟨(a⁻¹, b⁻¹), ?_⟩
      exact Prod.ext (mul_inv_mul_cancel a) (mul_inv_mul_cancel b)
    · let I : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
      let J : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
      refine ⟨(0, I), (0, J), fun h => ?_⟩
      have hz : (I * J).imK = (J * I).imK := congrArg (fun x : R => x.2.imK) h
      change (0 : ℝ) * 0 + 1 * 1 + 0 * 1 * 0 - 0 * 0 + 0 * 0 =
        0 * 0 + 0 * 0 + 0 * 0 * 0 - 1 * 1 + 0 * 0 at hz
      norm_num at hz
