import OMAStatements.S_mo_393087
import Mathlib

open OMA.S_mo_393087

open scoped Polynomial PowerSeries

noncomputable def includePolynomials : ℚ[X] →ₐ[ℚ] ℚ⟦X⟧ :=
  Polynomial.aeval PowerSeries.X

lemma include_eq (p : ℚ[X]) : includePolynomials p = p :=
  Polynomial.eval₂_C_X_eq_coe

lemma include_injective : Function.Injective includePolynomials := by
  intro p q h
  simpa only [include_eq, Polynomial.coe_inj] using h

lemma adjoin_variable :
    Algebra.adjoin ℚ ({PowerSeries.X} : Set ℚ⟦X⟧) = includePolynomials.range :=
  Algebra.adjoin_singleton_eq_range_aeval ℚ PowerSeries.X

noncomputable def evalAt (g : ℚ⟦X⟧) : ℚ[X][X] →ₐ[ℚ] ℚ⟦X⟧ :=
  Polynomial.eval₂AlgHom includePolynomials g (fun _ => Commute.all _ _)

lemma evalAt_range (g : ℚ⟦X⟧) : (evalAt g).range = generated g := by
  apply le_antisymm
  · rintro x ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      exact (evalAt g).map_add p q ▸ (generated g).add_mem hp hq
    | monomial n a =>
      have ha : includePolynomials a ∈ generated g := by
        have ha' : includePolynomials a ∈
            Algebra.adjoin ℚ ({PowerSeries.X} : Set ℚ⟦X⟧) := by
          rw [adjoin_variable]
          exact ⟨a, rfl⟩
        exact (Algebra.adjoin_mono (by simp [Set.singleton_subset_iff]) :
          Algebra.adjoin ℚ {PowerSeries.X} ≤ generated g) ha'
      have hg : g ∈ generated g := Algebra.subset_adjoin (by simp)
      simpa [evalAt, Polynomial.eval₂_monomial] using (generated g).mul_mem ha
        ((generated g).pow_mem hg n)
  · apply Algebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨Polynomial.C Polynomial.X, by simp [evalAt, include_eq]⟩
    · exact ⟨Polynomial.X, by simp [evalAt]⟩

lemma polynomial_countable (A : Type) [Semiring A] [Countable A] :
    Countable (Polynomial A) :=
  (show Function.Injective (fun p : Polynomial A => p.toFinsupp.coeff) from by
    intro p q h
    apply Polynomial.toFinsupp_injective
    cases hP : p.toFinsupp
    cases hQ : q.toFinsupp
    simp_all).countable

lemma uncountable_series : ¬ Countable ℚ⟦X⟧ := by
  intro h
  obtain ⟨s, hs⟩ := exists_surjective_nat ℚ⟦X⟧
  let z : ℚ⟦X⟧ := PowerSeries.mk fun n => PowerSeries.coeff n (s n) + 1
  obtain ⟨n, hn⟩ := hs z
  have hc := congrArg (PowerSeries.coeff n) hn
  have : PowerSeries.coeff n (s n) = PowerSeries.coeff n (s n) + 1 := by
    simpa only [z, PowerSeries.coeff_mk] using hc
  linarith

lemma exists_injective_eval : ∃ g : ℚ⟦X⟧, Function.Injective (evalAt g) := by
  let : Countable ℚ[X] := polynomial_countable ℚ
  let : Countable ℚ[X][X] := polynomial_countable ℚ[X]
  let P := {p : ℚ[X][X] // p ≠ 0}
  let Z : P → Set ℚ⟦X⟧ := fun p => {g | (p.val.map includePolynomials.toRingHom).IsRoot g}
  have hZ : (⋃ p, Z p).Countable := by
    apply Set.countable_iUnion
    intro p
    exact (Polynomial.finite_setOfPred_isRoot
      ((Polynomial.map_ne_zero_iff include_injective).2 p.property)).countable
  have hproper : (⋃ p, Z p) ≠ Set.univ := by
    intro h
    rw [h, Set.countable_univ_iff] at hZ
    exact uncountable_series hZ
  have hex : ∃ g, g ∉ ⋃ p, Z p := by
    by_contra! h
    exact hproper (Set.eq_univ_of_forall h)
  obtain ⟨g, hg⟩ := hex
  refine ⟨g, ?_⟩
  intro p q he
  by_contra hn
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hn
  apply hg
  apply Set.mem_iUnion.mpr
  refine ⟨⟨p - q, hsub⟩, ?_⟩
  change Polynomial.eval g (Polynomial.map includePolynomials.toRingHom (p - q)) = 0
  rw [Polynomial.eval_map]
  change evalAt g (p - q) = 0
  rw [map_sub, he, sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_393087.main := by
  obtain ⟨g, hg⟩ := exists_injective_eval
  refine ⟨g, ?_, ?_⟩
  · have h := (AlgEquiv.ofInjective (evalAt g) hg).toRingEquiv.ringKrullDim
    rw [evalAt_range] at h
    rw [← h]
    norm_num [ringKrullDim_eq_zero_of_field]
  · intro N
    let h : ℚ⟦X⟧ := (g.trunc N : ℚ[X])
    refine ⟨h, ?_, fun n hn => (PowerSeries.coeff_coe_trunc_of_lt hn).symm⟩
    have hm : h ∈ Algebra.adjoin ℚ ({PowerSeries.X} : Set ℚ⟦X⟧) := by
      rw [adjoin_variable]
      exact ⟨g.trunc N, include_eq _⟩
    have he : generated h = includePolynomials.range := by
      rw [← adjoin_variable, generated]
      apply le_antisymm
      · exact Algebra.adjoin_le fun x hx => by
          rcases (show x = PowerSeries.X ∨ x = h by simpa using hx) with rfl | rfl
          · exact Algebra.subset_adjoin rfl
          · exact hm
      · exact Algebra.adjoin_mono (by simp [Set.singleton_subset_iff])
    have hdim := (AlgEquiv.ofInjective includePolynomials include_injective).toRingEquiv.ringKrullDim
    rw [he, ← hdim]
    norm_num [ringKrullDim_eq_zero_of_field]
