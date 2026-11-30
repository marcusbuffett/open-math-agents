import OMAStatements.S_mo_279790

open scoped IntermediateField.algebraAdjoinAdjoin
open Algebra Set

theorem OMA.solution : type_of% @OMA.S_mo_279790.main := by
  intro k L _ _ _ _ K
  have general (h : trdeg k K = 1) (t : K) (ht : Transcendental k t) :
      Algebra.IsAlgebraic (IntermediateField.adjoin k (range fun _ : Unit => t)) K := by
    have hi : AlgebraicIndependent k (fun _ : Unit => t) :=
      (algebraicIndependent_singleton_iff ()).mpr ht
    have hb := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h])
    exact hb.isAlgebraic_field
  refine ⟨⟨?_, ?_⟩, general⟩
  · intro h
    have ht : Algebra.Transcendental k K := trdeg_ne_zero_iff.mp (by simp [h])
    obtain ⟨t, ht⟩ := ht.transcendental
    exact ⟨t, ht, general h t ht⟩
  · rintro ⟨t, ht, halg⟩
    have hi : AlgebraicIndependent k (fun _ : Unit => t) :=
      (algebraicIndependent_singleton_iff ()).mpr ht
    have hh : Algebra.IsAlgebraic (Algebra.adjoin k (range fun _ : Unit => t)) K :=
      Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin k (range fun _ : Unit => t)) _
    have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
      hi.isTranscendenceBasis_iff_isAlgebraic.mpr hh
    simpa using hb.cardinalMk_eq_trdeg.symm
