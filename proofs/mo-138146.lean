import OMAStatements.S_mo_138146
import Mathlib

open OMA.S_mo_138146
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_138146.main := by
  refine ⟨?_, inferInstance, inferInstance, ?_⟩
  · intro D _ _ f
    have heq :
        f.comp (Polynomial.aeval (0 : ℤ)) = f.comp (Polynomial.aeval (2 : ℤ)) ↔
          f 2 = 0 := by
      constructor
      · intro h
        simpa using (DFunLike.congr_fun h Polynomial.X).symm
      · intro h
        ext
        simpa using h.symm
    rw [heq]
    constructor
    · intro h
      have hker : I ≤ RingHom.ker f.toRingHom := Ideal.span_le.mpr (by simpa using h)
      refine ⟨Ideal.Quotient.liftₐ I f hker, ?_, ?_⟩
      · ext
      · intro g hg
        apply AlgHom.ext
        intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact DFunLike.congr_fun hg x
    · rintro ⟨g, hg, _⟩
      have h := DFunLike.congr_fun hg 2
      have h₂ : (Ideal.Quotient.mk I) 2 = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      change g ((Ideal.Quotient.mk I) 2) = f 2 at h
      simpa [h₂] using h.symm
  · let P : Algebra.Extension ℤ (ℤ ⧸ I) :=
      Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ ℤ I) Ideal.Quotient.mk_surjective
    have : Algebra.FormallySmooth ℤ P.Ring :=
      inferInstanceAs (Algebra.FormallySmooth ℤ ℤ)
    have hker : P.ker = I := by
      change RingHom.ker (Ideal.Quotient.mk I) = I
      exact Ideal.mk_ker
    let x : P.ker := ⟨2, by rw [hker]; exact Ideal.mem_span_singleton_self _⟩
    have hx : Algebra.Extension.Cotangent.mk x ≠ 0 := by
      intro h
      have hz : P.ker.toCotangent x = 0 :=
        congrArg Algebra.Extension.Cotangent.val h
      have hm := (Ideal.toCotangent_eq_zero P.ker x).mp hz
      change (2 : ℤ) ∈ P.ker ^ 2 at hm
      have hm' : (2 : ℤ) ∈ I ^ 2 := hker ▸ hm
      rw [show I ^ 2 = Ideal.span ({4} : Set ℤ) by
        simp [I, pow_two, Ideal.span_singleton_mul_span_singleton]] at hm'
      have hh := Ideal.mem_span_singleton.mp hm'
      norm_num at hh
    have h0 : P.cotangentComplex (Algebra.Extension.Cotangent.mk x) = 0 := by
      have hD : KaehlerDifferential.D ℤ P.Ring (x : P.Ring) = 0 := by
        change KaehlerDifferential.D ℤ ℤ 2 = 0
        exact Derivation.map_algebraMap _ _
      simp [hD]
    rw [← not_subsingleton_iff_nontrivial, ← P.cotangentComplex_injective_iff]
    intro h
    exact hx (h (h0.trans (map_zero _).symm))
