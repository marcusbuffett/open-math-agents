import OMAStatements.S_mo_331379

open OMA.S_mo_331379
open scoped BigOperators

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Set

theorem OMA.solution : type_of% @OMA.S_mo_331379.main := by
  intro R _ _ h U
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal
    ((U : Set (PrimeSpectrum R))ᶜ)).mp U.isOpen.isClosed_compl
  obtain ⟨f, hf⟩ : ∃ f : R, I.radical = (Ideal.span {f}).radical := by
    rcases h with h | h
    · exact h I
    · exact ⟨Submodule.IsPrincipal.generator I, by rw [Ideal.span_singleton_generator]⟩
  have hU : U = PrimeSpectrum.basicOpen f := by
    apply Opens.ext
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, ← compl_compl (U : Set (PrimeSpectrum R)), hI]
    congr 1
    rw [← PrimeSpectrum.zeroLocus_span ({f} : Set R)]
    exact PrimeSpectrum.zeroLocus_eq_iff.mpr hf
  subst U
  let : Algebra R ((Spec.structureSheaf R).obj.obj (op (PrimeSpectrum.basicOpen f))) :=
    AlgebraicGeometry.StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen f))
  have : IsLocalization.Away f ((Spec.structureSheaf R).obj.obj (op (PrimeSpectrum.basicOpen f))) :=
    AlgebraicGeometry.StructureSheaf.IsLocalization.to_basicOpen R f
  apply IsLocalization.of_le_of_exists_dvd (M := Submonoid.powers f)
  · intro g hg
    obtain ⟨n, rfl⟩ := hg
    change PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen (f ^ n)
    induction n with
    | zero => simp only [pow_zero, PrimeSpectrum.basicOpen_one]; exact le_top
    | succ n ih => rw [pow_succ, PrimeSpectrum.basicOpen_mul]; exact le_inf ih le_rfl
  · intro g hg
    change PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen g at hg
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ((PrimeSpectrum.basicOpen_le_basicOpen_iff f g).mp hg)
    exact ⟨f ^ n, ⟨n, rfl⟩, Ideal.mem_span_singleton.mp hn⟩
