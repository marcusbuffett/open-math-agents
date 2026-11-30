import OMAStatements.S_mo_309644

open OMA.S_mo_309644
open scoped BigOperators

open Set

private theorem stage_mono {α : Type} (step : Set (Set α) → Set (Set α)) :
    Monotone (stage step) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

private theorem stable_after {α : Type} (step : Set (Set α) → Set (Set α))
    {j k : ℕ} (hjk : j ≤ k) (hj : stage step (j + 1) = stage step j) :
    stage step (k + 1) = stage step k := by
  induction k, hjk using Nat.le_induction with
  | base => exact hj
  | succ k _ ih =>
    change stage step (k + 1) ∪ step (stage step (k + 1)) = _
    rw [ih]
    exact ih

private theorem outputs_omega {α : Type} {n : ℕ} (f : (Fin n → Set α) → Set α) :
    outputs f (⋃ j, stage (outputs f) j) ⊆ ⋃ j, stage (outputs f) j := by
  intro s hs
  obtain ⟨zs, hzs, rfl⟩ := hs
  choose j hj using fun i => mem_iUnion.mp (hzs i)
  let bound := Finset.univ.sup j
  refine mem_iUnion.mpr ⟨bound + 1, Or.inr ⟨zs, fun i => ?_, rfl⟩⟩
  exact stage_mono (outputs f) (Finset.le_sup (Finset.mem_univ i)) (hj i)

private abbrev Bits := Finset (Fin 3)

private def fBits (s : Bits) : Bits :=
  if s = {0} then ∅ else if s = {0, 1} then {1, 2} else s

private def gBits (s : Bits) : Bits :=
  if s = ∅ then {0, 1} else if s = {1, 2} then {0, 2} else s

private noncomputable def asSet (f : Bits → Bits) (z : Fin 1 → Set (Fin 3)) :
    Set (Fin 3) :=
  Fintype.finsetEquivSet (f (Fintype.finsetEquivSet.symm (z 0)))

private def stagesBits (f g : Bits → Bits) : ℕ → Finset Bits
  | 0 => Finset.univ.image fun i : Fin 3 => {i}
  | k + 1 => stagesBits f g k ∪
      ((stagesBits f g k).image f ∪ (stagesBits f g k).image g)

private theorem outputs_asSet (f : Bits → Bits) (S : Finset Bits) :
    outputs (asSet f) (Fintype.finsetEquivSet '' (S : Set Bits)) =
      Fintype.finsetEquivSet '' (↑(S.image f) : Set Bits) := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨b, hb, he⟩ := hz 0
    exact ⟨f b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by simp [asSet, ← he]⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨fun _ => Fintype.finsetEquivSet a, fun _ => ⟨a, ha, rfl⟩, by simp [asSet]⟩

private theorem stages_asSet (f g : Bits → Bits) (j : ℕ) :
    stage (joint (asSet f) (asSet g)) j =
      Fintype.finsetEquivSet '' (↑(stagesBits f g j) : Set Bits) := by
  induction j with
  | zero =>
    ext s
    simp only [stage, seed, stagesBits, Finset.coe_image, Finset.coe_univ,
      image_univ]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨{a}, ⟨a, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, by simp⟩
  | succ j ih =>
    simp only [stage, stagesBits, joint, ih, outputs_asSet, Finset.coe_union, image_union]

private theorem joint_self {α : Type} {n : ℕ} (f : (Fin n → Set α) → Set α) :
    joint f f = outputs f := by
  funext S
  exact union_self _

private theorem witness_terminates (f : Bits → Bits)
    (h : stagesBits f f 2 = stagesBits f f 1) : terminates (outputs (asSet f)) := by
  left
  refine ⟨inferInstance, 1, by simp, ?_⟩
  rw [← joint_self (asSet f), stages_asSet, stages_asSet, h]

theorem OMA.solution : type_of% @OMA.S_mo_309644.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro α n f
    constructor
    · rintro (⟨_, j, hj, he⟩ | ⟨hi, _⟩)
      · exact Or.inr (stable_after (outputs f) hj he)
      · exact Or.inl hi
    · intro h
      cases finite_or_infinite α with
      | inl hf =>
        left
        exact ⟨hf, Nat.card α, le_rfl, h.resolve_left (fun hi => hi.not_finite hf)⟩
      | inr hi =>
        exact Or.inr ⟨hi, outputs_omega f⟩
  · intro h
    have hf := witness_terminates fBits (by decide)
    have hg := witness_terminates gBits (by decide)
    rcases h (Fin 3) 1 1 (asSet fBits) (asSet gBits) hf hg with
      ⟨_, j, hj, he⟩ | ⟨hi, _⟩
    · simp at hj
      rw [stages_asSet, stages_asSet] at he
      have hfin : stagesBits fBits gBits (j + 1) = stagesBits fBits gBits j :=
        Finset.coe_injective (Fintype.finsetEquivSet.injective.image_injective he)
      have hne : ∀ i : Fin 4, stagesBits fBits gBits (i.val + 1) ≠
          stagesBits fBits gBits i.val := by decide
      exact hne ⟨j, by omega⟩ hfin
    · exact hi.not_finite inferInstance
  · intro h
    have hterm := witness_terminates fBits (by decide)
    let exampleSets : Fin 4 → Bits := ![{0}, {1}, {2}, ∅]
    have hex (i : Fin 4) : Fintype.finsetEquivSet (exampleSets i) ∈ obtainable (Fin 3) := by
      refine ⟨1, asSet fBits, hterm, 1, ?_⟩
      change _ ∈ seed (Fin 3) ∪ outputs (asSet fBits) (seed (Fin 3))
      fin_cases i
      · exact Or.inl ⟨0, by simp [exampleSets]⟩
      · exact Or.inl ⟨1, by simp [exampleSets]⟩
      · exact Or.inl ⟨2, by simp [exampleSets]⟩
      · refine Or.inr ⟨fun _ => Fintype.finsetEquivSet {0}, fun _ => ⟨0, by simp⟩, ?_⟩
        simp [asSet, fBits, exampleSets]
    have hinj : Function.Injective exampleSets := by decide
    let e : Fin 4 ↪ obtainable (Fin 3) :=
      ⟨fun i => ⟨Fintype.finsetEquivSet (exampleSets i), hex i⟩,
        fun _ _ he => hinj (Fintype.finsetEquivSet.injective (congrArg Subtype.val he))⟩
    have hcard := Cardinal.mk_le_of_injective e.injective
    rw [h (Fin 3)] at hcard
    norm_num at hcard
