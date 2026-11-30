import OMAStatements.S_mo_115799

open OMA.S_mo_115799
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

private theorem terminalTest_iff {C : Type*} [Category C] (A : C) :
    terminalTest A ↔ Nonempty (IsTerminal A) := by
  constructor
  · intro h
    exact ⟨IsTerminal.ofUniqueHom (fun X => (h X).choose)
      (fun X f => (h X).choose_spec.2 f trivial)⟩
  · rintro ⟨h⟩ X
    exact ⟨h.from X, trivial, fun f _ => h.hom_ext f (h.from X)⟩

theorem OMA.solution : type_of% @OMA.S_mo_115799.main := by
  intro C _ _ _ _ X candidates hComplete
  dsimp only
  have valid (c : ProductCandidate X) :
      validCandidate c ↔
        ¬ Nonempty (IsTerminal c.1) ∧ ¬ Nonempty (IsTerminal c.2.1) ∧
          Nonempty (IsLimit (BinaryFan.mk c.2.2.1 c.2.2.2)) := by
    unfold validCandidate
    rw [terminalTest_iff, terminalTest_iff]
    refine and_congr_right' (and_congr_right' ?_)
    constructor
    · intro h
      exact ⟨BinaryFan.IsLimit.mk _ (fun a b => (h _ a b).choose)
        (fun a b => (h _ a b).choose_spec.1.1)
        (fun a b => (h _ a b).choose_spec.1.2)
        (fun a b m hm₁ hm₂ => (h _ a b).choose_spec.2 m ⟨hm₁, hm₂⟩)⟩
    · rintro ⟨h⟩ Z a b
      exact ⟨BinaryFan.IsLimit.lift h a b,
        ⟨BinaryFan.IsLimit.lift_fst h a b, BinaryFan.IsLimit.lift_snd h a b⟩,
        fun m hm => BinaryFan.IsLimit.hom_ext h
          (hm.1.trans (BinaryFan.IsLimit.lift_fst h a b).symm)
          (hm.2.trans (BinaryFan.IsLimit.lift_snd h a b).symm)⟩
  simp_rw [← valid]
  constructor
  · intro c h
    unfold factorSearch at h
    have hp := List.find?_some (p := fun c : ProductCandidate X => decide (validCandidate c)) h
    exact of_decide_eq_true hp
  · unfold factorSearch
    rw [List.find?_eq_none]
    constructor
    · intro h ⟨c, hc⟩
      exact h c (hComplete c) (decide_eq_true hc)
    · intro h c _ hc
      exact h ⟨c, of_decide_eq_true hc⟩
