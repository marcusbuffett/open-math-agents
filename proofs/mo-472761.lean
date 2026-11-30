import OMAStatements.S_mo_472761
import Mathlib

open FirstOrder OMA.S_mo_472761
open scoped Cardinal

private lemma term_invariant {M α : Type} (P Q : ℕ → Set M) (t : L.Term α) (v : α → M) :
    @Language.Term.realize L M (interpretation P) α v t =
    @Language.Term.realize L M (interpretation Q) α v t := by
  cases t with
  | var => rfl
  | func f => exact Empty.elim f

private lemma formula_bound {α : Type} {n : ℕ} (φ : L.BoundedFormula α n) :
    ∃ b : ℕ, ∀ {M : Type} (P Q : ℕ → Set M), (∀ i < b, P i = Q i) →
      ∀ (v : α → M) (xs : Fin n → M),
        @Language.BoundedFormula.Realize L M (interpretation P) α n φ v xs ↔
        @Language.BoundedFormula.Realize L M (interpretation Q) α n φ v xs := by
  induction φ with
  | falsum => exact ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | equal t u =>
    refine ⟨0, fun P Q _ v xs => ?_⟩
    simp only [Language.BoundedFormula.Realize]
    rw [term_invariant P Q t, term_invariant P Q u]
  | rel R ts =>
    cases R with
    | unary i =>
      refine ⟨i + 1, fun P Q h v xs => ?_⟩
      change (@Language.Term.realize L _ (interpretation P) _
        (Sum.elim v xs) (ts 0) ∈ P i) ↔
        (@Language.Term.realize L _ (interpretation Q) _ (Sum.elim v xs) (ts 0) ∈ Q i)
      rw [term_invariant P Q (ts 0), h i (by omega)]
  | imp φ ψ ihφ ihψ =>
    obtain ⟨b, hb⟩ := ihφ
    obtain ⟨c, hc⟩ := ihψ
    refine ⟨max b c, fun P Q h v xs => ?_⟩
    exact (hb P Q (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))) v xs).imp
      (hc P Q (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))) v xs)
  | all φ ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨b, fun P Q h v xs => forall_congr' fun a => hb P Q h v (Fin.snoc xs a)⟩

private lemma sentence_bound (φ : Sentence) :
    ∃ b : ℕ, ∀ {M N : Type} (P : ℕ → Set M) (Q : ℕ → Set N)
      (_e : @Language.ElementaryEmbedding L N M (interpretation Q) (interpretation P))
      (_ : ¬ Countable M) (R : ℕ → Set N),
      (∀ i < b, Q i = R i) → (∀ i ≤ b, holds R (.cutoff i)) →
      (holds P φ ↔ holds R φ) := by
  induction φ with
  | firstOrder φ =>
    obtain ⟨b, hb⟩ := formula_bound φ
    refine ⟨b, fun P Q e _ R he _ => ?_⟩
    exact (@Language.ElementaryEmbedding.map_sentence L _ _ (interpretation Q) (interpretation P) e φ).symm.trans (hb Q R he default default)
  | cutoff n =>
    refine ⟨n, fun P Q _ h R _ hr => ?_⟩
    exact iff_of_true (Or.inl h) (hr n le_rfl)
  | neg φ ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨b, fun P Q e h R he hr => (hb P Q e h R he hr).not⟩
  | conj φ ψ ihφ ihψ =>
    obtain ⟨b, hb⟩ := ihφ
    obtain ⟨c, hc⟩ := ihψ
    refine ⟨max b c, fun P Q e h R he hr => ?_⟩
    exact (hb P Q e h R (fun i hi => he i (lt_of_lt_of_le hi (le_max_left _ _)))
      (fun i hi => hr i (hi.trans (le_max_left _ _)))).and
      (hc P Q e h R (fun i hi => he i (lt_of_lt_of_le hi (le_max_right _ _)))
        (fun i hi => hr i (hi.trans (le_max_right _ _))))

private lemma structure_eq {M : Type} (S : L.Structure M) :
    interpretation (fun i => {x | S.RelMap (.unary i) (fun _ => x)}) = S := by
  apply Language.Structure.ext
  · funext n s
    exact Empty.elim s
  · funext n s v
    cases s
    change S.RelMap _ (fun _ => v 0) = S.RelMap _ v
    exact congrArg (S.RelMap _) (funext fun j => congrArg v (Subsingleton.elim _ _))

private lemma language_countable : L.card ≤ ℵ₀ := by
  apply Cardinal.mk_le_aleph0_iff.mpr
  let encode : L.Symbols → ℕ
    | .inl ⟨_, s⟩ => Empty.elim s
    | .inr ⟨_, .unary i⟩ => i
  apply Function.Injective.countable (f := encode)
  rintro (⟨n, s⟩ | ⟨n, s⟩) (⟨m, t⟩ | ⟨m, t⟩) h
  · exact Empty.elim s
  · exact Empty.elim s
  · exact Empty.elim t
  · cases s with
    | unary i =>
      cases t with
      | unary j =>
        change i = j at h
        subst j
        rfl

theorem OMA.solution : type_of% @OMA.S_mo_472761.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro φ ⟨M, hM, P, hφ⟩
    by_cases hm : Countable M
    · exact ⟨M, hM, hm, P, hφ⟩
    · let _ := interpretation P
      obtain ⟨N, ⟨e⟩, hN⟩ := L.exists_elementaryEmbedding_card_eq_of_le M ℵ₀
        le_rfl (by simpa using language_countable)
        (by simpa using (Cardinal.aleph0_le_mk_iff.mpr
          (not_finite_iff_infinite.mp fun hf => hm hf.to_countable) : ℵ₀ ≤ #M))
      have hn : Countable N := Cardinal.mk_le_aleph0_iff.mp hN.le
      have ne : Nonempty N := Cardinal.mk_ne_zero_iff.mp (hN.trans_ne Cardinal.aleph0_ne_zero)
      let Q : ℕ → Set N := fun i => {x | N.str.RelMap (.unary i) (fun _ => x)}
      have he := structure_eq N.str
      have emb : @Language.ElementaryEmbedding L N M (interpretation Q) (interpretation P) := he.symm ▸ e
      obtain ⟨b, hb⟩ := sentence_bound φ
      let R : ℕ → Set N := fun i => if i < b then Q i else if i = b then Set.univ else ∅
      refine ⟨N, ne, hn, R, (hb P Q emb hm R (fun i hi => by simp [R, hi]) ?_).mp hφ⟩
      intro i hi
      refine Or.inr ⟨b, hi, ?_, ?_⟩
      · simp [R, Set.univ_nonempty]
      · intro j hj
        simp [R, show ¬ j < b by omega, show j ≠ b by omega]
  · exact ⟨ℝ, inferInstance, fun _ => ∅, fun _ => Or.inl (not_countable : ¬ Countable ℝ)⟩
  · rintro ⟨M, _, hm, P, h⟩
    obtain ⟨k, _, _, hk⟩ := (h 0).resolve_left (not_not_intro hm)
    obtain ⟨j, hj, hp, _⟩ := (h (k + 1)).resolve_left (not_not_intro hm)
    exact hp.ne_empty (hk j (by omega))
