import OMAStatements.S_mo_39466

open MvPolynomial OMA.S_mo_39466
open scoped BigOperators

private theorem proper_iff_zero {σ : Type} [Finite σ]
    (I : Ideal (MvPolynomial σ ℂ)) :
    I ≠ ⊤ ↔ (zeroLocus ℂ I).Nonempty := by
  constructor
  · intro h
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    have hr : I.radical = ⊤ := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), he, vanishingIdeal_empty]
    exact h (Ideal.radical_eq_top.mp hr)
  · rintro ⟨v, hv⟩ h
    simp [h] at hv

theorem OMA.solution : type_of% @OMA.S_mo_39466.main := by
  classical
  intro n k a c torus s u
  rw [proper_iff_zero, systemIdeal, zeroLocus_span]
  constructor
  · rintro ⟨x, hx, heq, htorus⟩
    let v : Option (Fin n) → ℂ := fun i => i.elim (∏ j, x j)⁻¹ x
    refine ⟨v, ?_⟩
    rintro p (hp | hp)
    · rcases hp with hp | hp
      · obtain ⟨j, rfl⟩ := hp
        simpa [equation, v] using heq j
      · obtain ⟨i, hi, rfl⟩ := hp
        simp [v, hx i hi]
    · cases torus
      · exact (Set.notMem_empty _ hp).elim
      · obtain rfl := Set.mem_singleton_iff.mp hp
        have hn : (∏ j, x j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => htorus rfl j)
        simp [v, hn]
  · rintro ⟨v, hv⟩
    refine ⟨fun i => v (some i), ?_, ?_, ?_⟩
    · intro i hi
      have he := hv _ (Or.inl (Or.inr ⟨i, hi, rfl⟩))
      simpa only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self_apply, sub_eq_zero] using he
    · intro j
      have he := hv _ (Or.inl (Or.inl (Set.mem_range_self j)))
      simpa [equation] using he
    · intro ht i hi
      subst torus
      have he := hv _ (Or.inr (Set.mem_singleton _))
      simp only [map_sub, map_mul, map_prod, aeval_X, map_one, sub_eq_zero] at he
      have hzero : (∏ j : Fin n, v (some j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp [hzero] at he
