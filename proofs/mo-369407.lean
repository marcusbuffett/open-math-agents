import OMAStatements.S_mo_369407

open OMA.S_mo_369407
open scoped BigOperators

open Set PrimeSpectrum

theorem OMA.solution : type_of% @OMA.S_mo_369407.main := by
  intro R _ p q _ _
  constructor
  · rintro ⟨f⟩
    let Z (r : R) : Set unitInterval := {t | r ∈ (f t).asIdeal}
    refine ⟨Z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      have h : Z r = f ⁻¹' ((basicOpen r : Set (PrimeSpectrum R))ᶜ) := by
        ext t
        simp [Z]
      rw [h]
      exact isOpen_basicOpen.isClosed_compl.preimage f.continuous
    · ext t
      simp [Z]
    · ext t
      simp [Z, Ideal.one_notMem]
    · intro r s
      ext t
      exact (f t).isPrime.mul_mem_iff_mem_or_mem
    · intro r s t ht
      exact (f t).asIdeal.add_mem ht.1 ht.2
    · intro r
      simp [Z]
    · intro r
      simp [Z]
  · rintro ⟨Z, hclosed, hzero, hone, hmul, hadd, hp, hq⟩
    let K (t : unitInterval) : Ideal R :=
      { carrier := {r | t ∈ Z r}
        zero_mem' := by simp [hzero]
        add_mem' := fun hr hs => hadd _ _ ⟨hr, hs⟩
        smul_mem' := fun r s hs => by
          change t ∈ Z (r * s)
          rw [hmul]
          exact Or.inr hs }
    have hprime (t : unitInterval) : (K t).IsPrime := by
      refine Ideal.isPrime_iff.mpr ⟨?_, ?_⟩
      · intro ht
        have h : (1 : R) ∈ K t := ht.symm ▸ Submodule.mem_top
        change t ∈ Z 1 at h
        simp [hone] at h
      · intro r s h
        change t ∈ Z (r * s) at h
        rwa [hmul] at h
    let f (t : unitInterval) : PrimeSpectrum R := ⟨K t, hprime t⟩
    have hc : Continuous f := by
      apply isTopologicalBasis_basic_opens.continuous_iff.mpr
      rintro _ ⟨r, rfl⟩
      have h : f ⁻¹' (basicOpen r : Set (PrimeSpectrum R)) = (Z r)ᶜ := by
        ext t
        exact mem_basicOpen r (f t)
      rw [h]
      exact (hclosed r).isOpen_compl
    refine ⟨⟨⟨f, hc⟩, ?_, ?_⟩⟩
    · apply PrimeSpectrum.ext
      exact Ideal.ext hp
    · apply PrimeSpectrum.ext
      exact Ideal.ext hq
