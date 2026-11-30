import OMAStatements.S_mo_392320

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hf hg hgi
  let : Fact (Irreducible g) := ⟨hgi⟩
  classical
  have root_criterion {K : Type} [Field K] (p : K[X]) (hp : p.natDegree = 3) :
      (¬ Irreducible p) ↔ ∃ x, p.IsRoot x := by
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hp
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    simp [Multiset.eq_zero_iff_forall_notMem, mem_roots hp0]
  let φ := algebraMap ℚ (AdjoinRoot g)
  have hdeg : (f.map φ).natDegree = 3 :=
    (natDegree_map_eq_of_injective φ.injective f).trans hf
  change (¬ Irreducible (f.map φ)) ↔ _
  rw [root_criterion _ hdeg]
  constructor
  · rintro ⟨x, hx⟩
    by_cases hfi : Irreducible f
    · right
      let : Fact (Irreducible f) := ⟨hfi⟩
      have hx' : f.eval₂ (Algebra.ofId ℚ (AdjoinRoot g)) x = 0 := by
        rw [eval₂_eq_eval_map]
        exact hx
      let j := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (AdjoinRoot g)) x hx'
      have hr : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ (AdjoinRoot g) := by
        change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {f}) =
          Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {g})
        rw [finrank_quotient_span_eq_natDegree, finrank_quotient_span_eq_natDegree, hf, hg]
      have hsur : Function.Surjective j :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
          (f := j.toLinearMap)).mp j.injective
      exact ⟨AlgEquiv.ofBijective j ⟨j.injective, hsur⟩⟩
    · exact Or.inl hfi
  · rintro (hfi | he)
    · obtain ⟨x, hx⟩ := (root_criterion f hf).mp hfi
      exact ⟨φ x, by rw [IsRoot.def, eval_map, eval₂_at_apply]; exact map_eq_zero φ |>.2 hx⟩
    · obtain ⟨e⟩ := he
      refine ⟨e (AdjoinRoot.root f), ?_⟩
      rw [IsRoot.def, eval_map, ← aeval_def, aeval_algHom_apply,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
