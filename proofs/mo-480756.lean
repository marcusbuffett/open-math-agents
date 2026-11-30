import OMAStatements.S_mo_480756
import Mathlib

open CategoryTheory Limits OMA.S_mo_480756

theorem OMA.solution : type_of% @OMA.S_mo_480756.main := by
  constructor
  · intro C _ A B D E p q f g w
    constructor
    · intro h T b
      constructor
      · intro x y hxy
        apply Subtype.ext
        exact h.hom_ext (congrArg Subtype.val hxy) (x.property.trans y.property.symm)
      · intro a
        exact ⟨⟨h.lift a.1 b a.property, h.lift_snd _ _ _⟩,
          Subtype.ext (h.lift_fst _ _ _)⟩
    · intro h
      refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_)
      · intro s
        exact ((h s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose.1
      · intro s
        exact congrArg Subtype.val ((h s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose_spec
      · intro s
        exact ((h s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose.property
      · intro s m hm₁ hm₂
        exact congrArg Subtype.val ((h s.pt s.snd).1
          (show fiberMap w s.snd ⟨m, hm₂⟩ =
              fiberMap w s.snd (((h s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose) from
            (Subtype.ext hm₁).trans (((h s.pt s.snd).2 ⟨s.fst, s.condition⟩).choose_spec).symm))
  · let w : CommSq refineTopology refineTopology (𝟙 indiscreteBool) (𝟙 indiscreteBool) :=
      ⟨rfl⟩
    refine ⟨w, ?_, ?_⟩
    · intro b
      constructor
      · intro x y hxy
        apply Subtype.ext
        ext p
        exact congrArg (fun z => z.val p) hxy
      · intro a
        let c : TopCat.of PUnit ⟶ discreteBool := TopCat.ofHom (ContinuousMap.const _ (b PUnit.unit))
        have hc : c ≫ refineTopology = b := by
          ext p
          cases p
          rfl
        refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
        exact hc.trans (by simpa using a.property.symm)
    · intro h
      let s := h.lift (𝟙 indiscreteBool) (𝟙 indiscreteBool) (by simp)
      have hs (x : Bool) : s x = x := by
        exact congrArg (fun z : indiscreteBool ⟶ indiscreteBool => z x) (h.lift_fst _ _ _)
      have ho := (show IsOpen ({true} : Set discreteBool) from by
        exact @isOpen_discrete _ _ ⟨rfl⟩ _).preimage s.hom.continuous
      have he : s ⁻¹' ({true} : Set discreteBool) = ({true} : Set indiscreteBool) := by
        ext x
        change s x = true ↔ x = true
        exact (congrArg (fun z : Bool => z = true) (hs x)).to_iff
      rw [he] at ho
      change @IsOpen Bool ⊤ {true} at ho
      rcases (TopologicalSpace.isOpen_top_iff ({true} : Set Bool)).mp ho with h | h
      · have : true ∈ ({true} : Set Bool) := by simp
        rw [h] at this
        exact this
      · have : false ∈ ({true} : Set Bool) := h.symm ▸ Set.mem_univ false
        simp at this
