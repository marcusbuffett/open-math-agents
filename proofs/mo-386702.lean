import OMAStatements.S_mo_386702
import Mathlib

open OMA.S_mo_386702

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category C] [HasPullbacks C]
variable {A O : C} {src tgt : A ⟶ O}

lemma precompose_multiply (m : pullback tgt src ⟶ A) {X Y : C}
    (u : X ⟶ Y) (a b : Y ⟶ A) (h : a ≫ tgt = b ≫ src) :
    u ≫ multiply m a b h =
      multiply m (u ≫ a) (u ≫ b)
        (by simpa only [Category.assoc] using congrArg (u ≫ ·) h) := by
  unfold multiply
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

noncomputable def Triple.precompose {X Y : C} (t : Triple src tgt Y) (u : X ⟶ Y) :
    Triple src tgt X where
  first := u ≫ t.first
  second := u ≫ t.second
  third := u ≫ t.third
  first_second := by simp only [Category.assoc, t.first_second]
  second_third := by simp only [Category.assoc, t.second_third]

lemma assocOn_precompose (m : pullback tgt src ⟶ A)
    (hs : m ≫ src = pullback.fst tgt src ≫ src)
    (ht : m ≫ tgt = pullback.snd tgt src ≫ tgt)
    {X Y : C} (u : X ⟶ Y) (t : Triple src tgt Y) (h : AssocOn m hs ht t) :
    AssocOn m hs ht (Triple.precompose t u) := by
  unfold AssocOn at h ⊢
  simpa only [precompose_multiply, Triple.precompose] using congrArg (u ≫ ·) h

lemma left_factors {X : C} (t : Triple src tgt X) :
    ∃ u : X ⟶ pullback (pullback.snd tgt src ≫ tgt) src,
      Triple.precompose (leftTriple src tgt) u = t := by
  let p := pullback.lift t.first t.second t.first_second
  have hp : p ≫ (pullback.snd tgt src ≫ tgt) = t.third ≫ src := by
    simp only [p, pullback.lift_snd_assoc, t.second_third]
  refine ⟨pullback.lift p t.third hp, ?_⟩
  cases t
  simp [Triple.precompose, leftTriple, p, pullback.lift_fst, pullback.lift_snd,
    pullback.lift_fst_assoc]

lemma right_factors {X : C} (t : Triple src tgt X) :
    ∃ u : X ⟶ pullback tgt (pullback.fst tgt src ≫ src),
      Triple.precompose (rightTriple src tgt) u = t := by
  let p := pullback.lift t.second t.third t.second_third
  have hp : t.first ≫ tgt = p ≫ (pullback.fst tgt src ≫ src) := by
    simp only [p, pullback.lift_fst_assoc, t.first_second]
  refine ⟨pullback.lift t.first p hp, ?_⟩
  cases t
  simp [Triple.precompose, rightTriple, p, pullback.lift_fst, pullback.lift_snd,
    pullback.lift_snd_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_386702.main := by
  intro C _ _ A O src tgt m hs ht
  constructor
  · refine ⟨fun h => h _ _, ?_⟩
    intro h X t
    obtain ⟨u, hu⟩ := left_factors t
    rw [← hu]
    exact assocOn_precompose m hs ht u _ h
  · refine ⟨fun h => h _ _, ?_⟩
    intro h X t
    obtain ⟨u, hu⟩ := right_factors t
    rw [← hu]
    exact assocOn_precompose m hs ht u _ h
