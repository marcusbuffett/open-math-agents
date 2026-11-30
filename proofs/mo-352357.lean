import OMAStatements.S_mo_352357

open OMA.S_mo_352357

theorem OMA.solution : type_of% @OMA.S_mo_352357.main := by
  intro R _ hnonsing hext a
  obtain ⟨K, L, hKL, hess⟩ := hext (annihilator a)
  have hmem (x b : Rᵐᵒᵖ) : x ∈ annihilator b ↔ x * b = 0 := Iff.rfl
  have hKa : K ≤ annihilator a := by
    intro x hx
    apply (hmem x a).2
    apply hnonsing
    refine ⟨le_top, ?_⟩
    intro J _ hJ
    obtain ⟨j, hj, hjne⟩ : ∃ j, j ∈ J ∧ j ≠ 0 := by
      by_contra! h
      exact hJ (le_antisymm (fun y hy => by simpa [h y hy]) bot_le)
    by_cases hzero : j * x = 0
    · exact ⟨j, hj, (hmem _ _).2 (by rw [← mul_assoc, hzero, zero_mul]), hjne⟩
    let M : Ideal Rᵐᵒᵖ :=
      LinearMap.range ((LinearMap.id : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ).smulRight (j * x))
    have hM : j * x ∈ M := ⟨1, one_mul _⟩
    have hMne : M ≠ ⊥ := by
      intro h
      exact hzero (by simpa [h] using hM)
    have hMK : M ≤ K := by
      rintro _ ⟨t, rfl⟩
      exact K.mul_mem_left t (K.mul_mem_left j hx)
    obtain ⟨z, ⟨t, rfl⟩, hz, hzne⟩ := hess.2 M hMK hMne
    change (t * (j * x)) * a = 0 at hz
    change t * (j * x) ≠ 0 at hzne
    refine ⟨t * j, J.mul_mem_left t hj, (hmem _ _).2 ?_, ?_⟩
    · simpa only [mul_assoc] using hz
    · intro h
      exact hzne (by rw [← mul_assoc, h, zero_mul])
  obtain ⟨e, he, f, hf, heq⟩ : ∃ e ∈ K, ∃ f ∈ L, e + f = 1 := by
    apply Submodule.mem_sup.mp
    rw [hKL.sup_eq_top]
    exact Submodule.mem_top
  have fixed (x : Rᵐᵒᵖ) (hx : x ∈ K) : x * e = x := by
    have hs : x * e + x * f = x := by rw [← mul_add, heq, mul_one]
    have hxf : x * f ∈ K := by
      have h : x * f = x - x * e := eq_sub_of_add_eq' hs
      exact h ▸ K.sub_mem hx (K.mul_mem_left x he)
    have hxzero : x * f = 0 :=
      Submodule.disjoint_def.mp hKL.disjoint _ hxf (L.mul_mem_left x hf)
    simpa [hxzero] using hs
  refine ⟨e, fixed e he, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    exact ⟨x, (fixed x (hess.1 ((hmem _ _).2 hx))).symm⟩
  · rintro ⟨y, rfl⟩
    exact (hmem _ _).1 (hKa (K.mul_mem_left y he))
