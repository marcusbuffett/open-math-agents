import OMAStatements.S_mo_156040

open OMA.S_mo_156040

private theorem ann_mem {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {x : M} {r : R} : r ∈ ann x ↔ r • x = 0 := by
  simp [ann, Submodule.mem_colon]

private theorem weak_iff {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {P Q : Ideal R} (hP : SquareZeroPrime P) :
    WeakAss (M := M) Q ↔ Q = P ∧ ∃ x : M, x ≠ 0 := by
  constructor
  · rintro ⟨hq, x, hx, -⟩
    refine ⟨hP.2.1 Q hq, x, fun hz => ?_⟩
    exact hq.ne_top (Ideal.eq_top_of_isUnit_mem _ (hx (ann_mem.mpr (by simp [hz]))) isUnit_one)
  · rintro ⟨rfl, x, hx⟩
    have hproper : ann (R := R) x ≠ ⊤ := by
      intro h
      have h1 : (1 : R) ∈ ann x := h ▸ (show (1 : R) ∈ (⊤ : Ideal R) from trivial)
      exact hx (by simpa using ann_mem.mp h1)
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal (ann x) hproper
    have he := hP.2.1 Q hQ.isPrime
    exact ⟨hP.1, x, he ▸ hle, fun Q hQ _ _ => hP.2.1 Q hQ⟩

private theorem associated_iff {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {P Q : Ideal R} (hP : SquareZeroPrime P) : WeakAss (M := M) Q ↔ Ass (M := M) Q := by
  constructor
  · intro h
    obtain ⟨heq, x, hx⟩ := (weak_iff hP).mp h
    subst Q
    have hprod (a b : R) (ha : a ∈ P) (hb : b ∈ P) : a * b = 0 := by
      have hm := show a * b ∈ P * P from Ideal.mul_mem_mul ha hb
      rwa [← pow_two P, hP.2.2, Ideal.mem_bot] at hm
    have hy : ∃ y : M, y ≠ 0 ∧ P ≤ ann y := by
      by_cases he : P ≤ ann x
      · exact ⟨x, hx, he⟩
      · obtain ⟨a, ha, hax⟩ := SetLike.not_le_iff_exists.mp he
        refine ⟨a • x, fun h => hax (ann_mem.mpr h), fun b hb => ann_mem.mpr ?_⟩
        rw [← mul_smul, hprod b a hb ha, zero_smul]
    obtain ⟨y, hy, hle⟩ := hy
    have hn : ann (R := R) y ≠ ⊤ := by
      intro h
      have h1 : (1 : R) ∈ ann y := h ▸ (show (1 : R) ∈ (⊤ : Ideal R) from trivial)
      exact hy (by simpa using ann_mem.mp h1)
    obtain ⟨I, hI, hIy⟩ := Ideal.exists_le_maximal (ann y) hn
    exact ⟨hP.1, y, le_antisymm (hP.2.1 I hI.isPrime ▸ hIy) hle⟩
  · rintro ⟨hQ, x, rfl⟩
    exact ⟨hQ, x, le_rfl, fun I _ h₁ h₂ => le_antisymm h₂ h₁⟩

private abbrev ExampleRing := TrivSqZeroExt ℚ (ℕ →₀ ℚ)

private theorem example_square :
    SquareZeroPrime (TrivSqZeroExt.kerIdeal ℚ (ℕ →₀ ℚ)) := by
  let K := TrivSqZeroExt.kerIdeal ℚ (ℕ →₀ ℚ)
  have hK : K.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (TrivSqZeroExt.fstHom ℚ ℚ (ℕ →₀ ℚ)).toRingHom
      (fun a => ⟨TrivSqZeroExt.inl a, by simp⟩)
  refine ⟨hK.isPrime, ?_, TrivSqZeroExt.kerIdeal_sq _ _⟩
  intro Q hQ
  apply (hK.eq_of_le hQ.ne_top ?_).symm
  intro x hx
  have hxx : x * x ∈ K * K := Ideal.mul_mem_mul hx hx
  rw [← pow_two K, show K ^ 2 = ⊥ from TrivSqZeroExt.kerIdeal_sq _ _, Ideal.mem_bot] at hxx
  exact (hQ.mem_or_mem (hxx ▸ Q.zero_mem)).elim id id

private theorem example_not_noetherian : ¬ IsNoetherianRing ExampleRing := by
  classical
  intro h
  let K := TrivSqZeroExt.kerIdeal ℚ (ℕ →₀ ℚ)
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg _).mp h K
  let d := s.biUnion fun r => r.snd.support
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset d
  let π : ExampleRing →ₐ[ℚ] TrivSqZeroExt ℚ ℚ :=
    TrivSqZeroExt.map (Finsupp.lapply j)
  have hsub : K ≤ RingHom.ker π := by
    rw [← hs]
    apply Ideal.span_le.mpr
    intro r hr
    have hrK : r ∈ K := hs ▸ Ideal.subset_span hr
    have hrj : r.snd j = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hh
      exact hj (Finset.mem_biUnion.mpr ⟨r, hr, hh⟩)
    change π r = 0
    rw [(TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ r).mp hrK]
    simp [π, hrj]
  let x : ExampleRing := TrivSqZeroExt.inr (Finsupp.single j 1)
  have hx : x ∈ K := (TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ x).mpr (by simp [x])
  have hz : π x = 0 := hsub hx
  have hsnd := congrArg TrivSqZeroExt.snd hz
  simp [x, π] at hsnd

theorem OMA.solution : type_of% @OMA.S_mo_156040.main := by
  constructor
  · intro R _ P hP
    refine ⟨fun M _ _ Q => associated_iff hP, ?_⟩
    intro M N _ _ _ _ f Q hf
    rw [weak_iff hP, weak_iff hP]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      exact ⟨f x, fun h => hx (hf.1 (by simpa using h))⟩
    · rintro ⟨y, hy⟩
      have htop : (⊤ : Submodule R N) ≠ ⊥ := fun h =>
        hy (by simpa [h] using (show y ∈ (⊤ : Submodule R N) from trivial))
      have hr : LinearMap.range f ≠ ⊥ := by simpa using hf.2 ⊤ htop
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
      obtain ⟨x, rfl⟩ := hz
      exact ⟨x, fun h => hz0 (by simp [h])⟩
  · exact ⟨ExampleRing, inferInstance, example_not_noetherian, _, example_square⟩
