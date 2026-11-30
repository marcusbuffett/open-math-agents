import OMAStatements.S_arxiv_2610_40076

namespace OMA.S_arxiv_2610_40076

open scoped BigOperators Matrix

private def previous (i : Node) (x : Fin 8) : Option (Fin 8) :=
  match i.val, x.val with
  | 0, 0 => some 1
  | 0, 5 => some 4
  | 1, 1 => some 2
  | 1, 6 => some 5
  | 2, 2 => some 3
  | 2, 7 => some 6
  | 3, 2 => some 7
  | 3, 3 => some 6
  | _, _ => none

private def nextWeight (i : Node) (x : Fin 8) : Option (Fin 8) :=
  match i.val, x.val with
  | 0, 1 => some 0
  | 0, 4 => some 5
  | 1, 2 => some 1
  | 1, 5 => some 6
  | 2, 3 => some 2
  | 2, 6 => some 7
  | 3, 6 => some 3
  | 3, 7 => some 2
  | _, _ => none

private def vectorWeight (i : Node) (x : Fin 8) : ℤ :=
  match i.val, x.val with
  | 0, 0 => 1
  | 0, 1 => -1
  | 0, 4 => -1
  | 0, 5 => 1
  | 1, 1 => 1
  | 1, 2 => -1
  | 1, 5 => -1
  | 1, 6 => 1
  | 2, 2 => 1
  | 2, 3 => -1
  | 2, 6 => -1
  | 2, 7 => 1
  | 3, 2 => 1
  | 3, 3 => 1
  | 3, 6 => -1
  | 3, 7 => -1
  | _, _ => 0

private def vectorModule : WeightModule ℚ (Fin 8) where
  weight := vectorWeight
  pos i x := (previous i x).toList.map fun y => (y, 1)
  neg i x := (nextWeight i x).toList.map fun y => (y, 1)

private def dualModule : WeightModule ℚ (Fin 8) where
  weight i x := -vectorModule.weight i x
  pos i x := (nextWeight i x).toList.map fun y => (y, -2)
  neg i x := (previous i x).toList.map fun y => (y, -(1 / 2))

private def projection (x : Fin 8 × Fin 8) : ℚ :=
  if x.1 = x.2 ∧ x.1 < 2 then 1 else 0

private def requiredWeight (word : Word) (i : Node) : ℤ :=
  (word.map (cartan i)).sum

private def WeightModule.respectsWeight {X : Type*} (V : WeightModule ℚ X) : Prop :=
  ∀ (i j : Node) (x : X), (V.pos j x).Forall fun yc =>
    V.weight i x = V.weight i yc.1 + cartan i j

private theorem respectsTensor {X Y : Type*} (V : WeightModule ℚ X) (W : WeightModule ℚ Y)
    (hv : V.respectsWeight) (hw : W.respectsWeight) : (V.tensor W).respectsWeight := by
  intro i j x
  rw [List.forall_iff_forall_mem]
  intro y hy
  simp only [WeightModule.tensor, List.mem_append, List.mem_map] at hy
  rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · simp only [WeightModule.tensor]
    have := List.forall_iff_forall_mem.mp (hv i j x.1) z hz
    omega
  · simp only [WeightModule.tensor]
    have := List.forall_iff_forall_mem.mp (hw i j x.2) z hz
    omega

private theorem coeffZero {X : Type*} (V : WeightModule ℚ X) (v : X → ℚ)
    (hv : V.respectsWeight) (h0 : ∀ i x, v x ≠ 0 → V.weight i x = 0)
    (w : Word) (x : X) (i : Node) (h : V.weight i x ≠ requiredWeight w i) :
    V.coeff v w x = 0 := by
  induction w generalizing x with
  | nil =>
    change v x = 0
    by_contra e
    exact h (h0 i x e)
  | cons j w ih =>
    unfold WeightModule.coeff WeightModule.act
    rw [List.sum_eq_zero]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have e := List.forall_iff_forall_mem.mp (hv i j x) b hb
    have hne : V.weight i b.1 ≠ requiredWeight w i := by
      intro hh
      apply h
      rw [show requiredWeight (j :: w) i = cartan i j + requiredWeight w i from rfl]
      omega
    simp [ih b.1 hne]

private def pairedModule := vectorModule.tensor dualModule

private def tensorModule := pairedModule.tensor pairedModule

private def startingVector (x : (Fin 8 × Fin 8) × (Fin 8 × Fin 8)) : ℚ :=
  projection x.1 * projection x.2

private def coeffQ (x : (Fin 8 × Fin 8) × (Fin 8 × Fin 8)) (w : Word) : ℚ :=
  if ∀ i, tensorModule.weight i x = requiredWeight w i
  then tensorModule.coeff startingVector w x else 0

private theorem coeffQ_eq (x : (Fin 8 × Fin 8) × (Fin 8 × Fin 8)) (w : Word) :
    coeffQ x w = tensorModule.coeff startingVector w x := by
  unfold coeffQ
  split
  · rfl
  · rename_i h
    push Not at h
    obtain ⟨i, hi⟩ := h
    symm
    apply coeffZero _ _ ?_ ?_ _ _ i hi
    · have hv : vectorModule.respectsWeight := by
        unfold WeightModule.respectsWeight
        decide +kernel
      have hd : dualModule.respectsWeight := by
        unfold WeightModule.respectsWeight
        decide +kernel
      exact respectsTensor _ _ (respectsTensor _ _ hv hd) (respectsTensor _ _ hv hd)
    · intro i y hy
      have hp : ∀ i x, projection x ≠ 0 → pairedModule.weight i x = 0 := by
        decide +kernel
      change pairedModule.weight i y.1 + pairedModule.weight i y.2 = 0
      rw [hp i y.1 (fun h => hy (by simp [startingVector, h])),
        hp i y.2 (fun h => hy (by simp [startingVector, h])), add_zero]

private def WeightModule.extendScalars {X : Type*} (V : WeightModule ℚ X) :
    WeightModule ℂ X where
  weight := V.weight
  pos i x := (V.pos i x).map fun (y, c) => (y, (c : ℂ))
  neg i x := (V.neg i x).map fun (y, c) => (y, (c : ℂ))

private theorem castAct {X : Type*} (l : X → List (X × ℚ)) (f : X → ℚ) (x : X) :
    WeightModule.act (fun t => (l t).map fun (y, c) => (y, (c : ℂ)))
        (fun y => (f y : ℂ)) x = ((WeightModule.act l f x : ℚ) : ℂ) := by
  unfold WeightModule.act
  dsimp only
  generalize l x = entries
  induction entries with
  | nil => simp
  | cons a r ih =>
    rcases a with ⟨y, c⟩
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul]
    rw [ih]

private theorem castAction {X : Type*} (l : X → List (X × ℚ)) (f : X → ℚ) :
    WeightModule.act (fun t => (l t).map fun (y, c) => (y, (c : ℂ)))
      (fun y => (f y : ℂ)) = fun x => ((WeightModule.act l f x : ℚ) : ℂ) :=
  funext (castAct l f)

private theorem castBasis {X : Type*} [DecidableEq X] (y : X) :
    (basisVector y : X → ℂ) = fun z => ((basisVector y z : ℚ) : ℂ) := by
  funext z
  by_cases h : z = y <;> simp [basisVector, h]

private theorem castTypeOne {X : Type*} [DecidableEq X] (V : WeightModule ℚ X)
    (h : V.typeOne) : V.extendScalars.typeOne := by
  unfold WeightModule.typeOne at *
  dsimp only at *
  obtain ⟨hp, hn, hm, hc, hs⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j, x, y⟩ hc
    apply hp (i, j, x, y)
    intro h
    exact hc (by simp [WeightModule.extendScalars, castBasis, castAction, h])
  · rintro ⟨i, j, x, y⟩ hc
    apply hn (i, j, x, y)
    intro h
    exact hc (by simp [WeightModule.extendScalars, castBasis, castAction, h])
  · rintro ⟨i, j, x, y⟩
    have e := congrArg (fun a : ℚ => (a : ℂ)) (hm (i, j, x, y))
    simpa [WeightModule.extendScalars, castBasis, castAction, apply_ite] using e
  · rintro ⟨i, j, x, y⟩ hij
    obtain ⟨p, n⟩ := hc (i, j, x, y) hij
    exact ⟨by simpa [WeightModule.extendScalars, castBasis, castAction] using
      congrArg (fun a : ℚ => (a : ℂ)) p,
      by simpa [WeightModule.extendScalars, castBasis, castAction] using
        congrArg (fun a : ℚ => (a : ℂ)) n⟩
  · rintro ⟨i, j, x, y⟩ hij
    obtain ⟨p, n⟩ := hs (i, j, x, y) hij
    exact ⟨by simpa [WeightModule.extendScalars, castBasis, castAction] using
      congrArg (fun a : ℚ => (a : ℂ)) p,
      by simpa [WeightModule.extendScalars, castBasis, castAction] using
        congrArg (fun a : ℚ => (a : ℂ)) n⟩

private theorem castTensor {X Y : Type*} (V : WeightModule ℚ X) (W : WeightModule ℚ Y) :
    (V.tensor W).extendScalars = V.extendScalars.tensor W.extendScalars := by
  simp [WeightModule.tensor, WeightModule.extendScalars, List.map_map,
    List.map_append, Function.comp_def]

private theorem castCoeff {X : Type*} (V : WeightModule ℚ X) (v : X → ℚ)
    (w : Word) (x : X) :
    V.extendScalars.coeff (fun y => (v y : ℂ)) w x = ((V.coeff v w x : ℚ) : ℂ) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [WeightModule.coeff]
    rw [show V.extendScalars.coeff (fun y => (v y : ℂ)) w =
      (fun y => (V.coeff v w y : ℂ)) from funext ih]
    exact castAct (V.pos i) (V.coeff v w) x

private theorem castFixed {X : Type*} (V : WeightModule ℚ X) (v : X → ℚ)
    (h : V.leviFixed v) : V.extendScalars.leviFixed (fun y => (v y : ℂ)) := by
  refine ⟨fun i x hx => h.1 i x (fun e => hx (by simp [e])), ?_⟩
  intro i hi x
  simp [WeightModule.extendScalars, castAct, (h.2 i hi x).1, (h.2 i hi x).2]

private theorem castPair (f : Word → ℚ) (p : Expansion) :
    pairing (fun w => (f w : ℂ)) p = ((pairing f p : ℚ) : ℂ) := by
  induction p with
  | nil => simp [pairing]
  | cons a r ih =>
    simp only [pairing, List.map_cons, List.sum_cons] at ih ⊢
    rw [Rat.cast_add, ih]
    simp [Coefficient.value]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem validVector : vectorModule.typeOne := by
  unfold WeightModule.typeOne
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem validDual : dualModule.typeOne := by
  unfold WeightModule.typeOne
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem fixedProjection : (vectorModule.tensor dualModule).leviFixed projection := by
  unfold WeightModule.leviFixed
  decide +kernel
private def testStates : Fin 46 → Fin 8 × Fin 8 × Fin 8 × Fin 8 := ![
  (0, 2, 0, 2),
  (0, 3, 0, 5),
  (0, 3, 1, 4),
  (0, 2, 0, 5),
  (0, 2, 1, 4),
  (0, 4, 1, 7),
  (0, 5, 0, 7),
  (0, 2, 0, 3),
  (0, 3, 0, 3),
  (0, 3, 0, 6),
  (0, 6, 0, 6),
  (0, 0, 0, 4),
  (0, 2, 0, 6),
  (0, 6, 0, 7),
  (0, 2, 0, 7),
  (0, 7, 0, 7),
  (0, 2, 1, 2),
  (0, 3, 1, 5),
  (0, 5, 1, 3),
  (0, 5, 1, 6),
  (0, 6, 1, 5),
  (0, 2, 1, 5),
  (0, 5, 1, 2),
  (0, 5, 1, 7),
  (0, 7, 1, 5),
  (0, 2, 1, 3),
  (0, 3, 1, 2),
  (0, 3, 1, 3),
  (0, 3, 1, 6),
  (0, 6, 1, 3),
  (0, 6, 1, 6),
  (0, 6, 1, 7),
  (0, 7, 1, 6),
  (0, 2, 1, 7),
  (0, 7, 1, 2),
  (0, 7, 1, 7),
  (1, 2, 1, 2),
  (1, 2, 1, 3),
  (1, 3, 1, 3),
  (1, 3, 1, 6),
  (1, 6, 1, 6),
  (0, 0, 1, 5),
  (1, 2, 1, 6),
  (1, 6, 1, 7),
  (1, 2, 1, 7),
  (1, 7, 1, 7)]

private def testColumns : Fin 46 → Fin 9 × Fin 9 := ![
  (1, 1),
  (4, 8),
  (8, 4),
  (1, 8),
  (8, 1),
  (5, 8),
  (8, 5),
  (1, 4),
  (4, 4),
  (4, 7),
  (7, 7),
  (1, 7),
  (4, 5),
  (5, 7),
  (1, 5),
  (5, 5),
  (0, 1),
  (2, 8),
  (8, 2),
  (6, 8),
  (8, 6),
  (0, 8),
  (8, 0),
  (3, 8),
  (8, 3),
  (0, 4),
  (1, 2),
  (2, 4),
  (2, 7),
  (4, 6),
  (6, 7),
  (3, 7),
  (5, 6),
  (0, 5),
  (1, 3),
  (3, 5),
  (0, 0),
  (0, 2),
  (2, 2),
  (2, 6),
  (6, 6),
  (0, 6),
  (2, 3),
  (3, 6),
  (0, 3),
  (3, 3)]

private def certificateInv (i j : Fin 46) : ℚ :=
  match i.val, j.val with
  | 0, 0 => (1 / 80)
  | 1, 1 => ((-5) / 96768)
  | 1, 2 => (17 / 96768)
  | 2, 1 => (17 / 193536)
  | 2, 2 => ((-5) / 48384)
  | 3, 3 => ((-5) / 24192)
  | 3, 4 => (17 / 24192)
  | 4, 3 => (17 / 48384)
  | 4, 4 => ((-5) / 12096)
  | 5, 5 => ((-11) / 110592)
  | 5, 6 => ((-1) / 64512)
  | 6, 5 => (1 / 6912)
  | 6, 6 => (1 / 8064)
  | 7, 7 => (1 / 128)
  | 8, 8 => (1 / 1280)
  | 9, 9 => (1 / 2048)
  | 10, 10 => (1 / 20480)
  | 11, 11 => ((-3) / 2048)
  | 11, 12 => (1 / 1024)
  | 12, 11 => (1 / 1024)
  | 12, 12 => (1 / 512)
  | 13, 13 => (1 / 1024)
  | 14, 14 => (1 / 128)
  | 15, 15 => (1 / 1280)
  | 16, 16 => ((-1) / 8)
  | 17, 17 => (5 / 24192)
  | 17, 18 => ((-1) / 8064)
  | 18, 17 => ((-17) / 48384)
  | 18, 18 => (1 / 64512)
  | 19, 19 => ((-1) / 32256)
  | 19, 20 => (5 / 96768)
  | 20, 19 => (1 / 258048)
  | 20, 20 => ((-17) / 193536)
  | 21, 21 => (5 / 6048)
  | 21, 22 => ((-1) / 2016)
  | 22, 21 => ((-17) / 12096)
  | 22, 22 => (1 / 16128)
  | 23, 23 => ((-1) / 8064)
  | 23, 24 => (5 / 24192)
  | 24, 23 => (1 / 64512)
  | 24, 24 => ((-17) / 48384)
  | 25, 26 => ((-1) / 32)
  | 26, 25 => ((-1) / 32)
  | 27, 27 => ((-1) / 128)
  | 28, 29 => ((-1) / 512)
  | 29, 28 => ((-1) / 512)
  | 30, 30 => ((-1) / 2048)
  | 31, 31 => ((-1) / 512)
  | 32, 32 => ((-1) / 512)
  | 33, 34 => ((-1) / 32)
  | 34, 33 => ((-1) / 32)
  | 35, 35 => ((-1) / 128)
  | 36, 36 => (1 / 20)
  | 37, 37 => (1 / 32)
  | 38, 38 => (1 / 320)
  | 39, 39 => (1 / 512)
  | 40, 40 => (1 / 5120)
  | 41, 41 => (3 / 256)
  | 41, 42 => (1 / 256)
  | 42, 41 => ((-1) / 128)
  | 42, 42 => (1 / 128)
  | 43, 43 => (1 / 256)
  | 44, 44 => (1 / 32)
  | 45, 45 => (1 / 320)
  | _, _ => 0
private def testState (i : Fin 46) : (Fin 8 × Fin 8) × (Fin 8 × Fin 8) :=
  let (a, b, c, d) := testStates i
  ((a, b), (c, d))

private def testPairing (i j : Fin 46) : ℚ :=
  pairing (coeffQ (testState i)) (pairExpansion (testColumns j))

private def expansionWeight (e : Expansion) (i : Node) : ℤ :=
  requiredWeight (e.head?.map Prod.fst |>.getD []) i

private def homogeneous (e : Expansion) : Prop :=
  e.Forall fun wc => ∀ i, requiredWeight wc.1 i = expansionWeight e i

private theorem frameHomogeneous (i : Fin 9) : homogeneous (frame i) := by
  fin_cases i <;> (unfold homogeneous; decide +kernel)

private theorem pairHomogeneous (ij : Index) : homogeneous (pairExpansion ij) := by
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;> (unfold homogeneous; decide +kernel)

private theorem pairingZero {x : (Fin 8 × Fin 8) × (Fin 8 × Fin 8)} {e : Expansion}
    (homog : homogeneous e) (h : ¬ ∀ i, tensorModule.weight i x = expansionWeight e i) :
    pairing (coeffQ x) e = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  unfold pairing
  rw [List.sum_eq_zero]
  intro a ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  have wz := List.forall_iff_forall_mem.mp homog z hz i
  unfold coeffQ
  have hne : ¬ ∀ j, tensorModule.weight j x = requiredWeight z.1 j :=
    fun hh => hi ((hh i).trans wz)
  simp [hne]

private theorem allMissTangent (i : Fin 46) :
    (¬ ∀ j, tensorModule.weight j (testState i) = requiredWeight [] j) ∧
    ∀ k : Fin 9, ¬ ∀ j, tensorModule.weight j (testState i) = expansionWeight (frame k) j := by
  fin_cases i <;> decide +kernel

private theorem testsInIdeal (i : Fin 46) :
    coeffQ (testState i) [] = 0 ∧ ∀ j : Fin 9, pairing (coeffQ (testState i)) (frame j) = 0 := by
  refine ⟨?_, fun j => pairingZero (frameHomogeneous j) ((allMissTangent i).2 j)⟩
  simp [coeffQ, (allMissTangent i).1]

private theorem coefficient_mem (i : Fin 46) :
    (fun w => (coeffQ (testState i) w : ℂ)) ∈ coefficients := by
  apply Submodule.subset_span
  right
  refine ⟨8, 8, 8, 8, vectorModule.extendScalars, dualModule.extendScalars,
    vectorModule.extendScalars, dualModule.extendScalars,
    castTypeOne _ validVector, castTypeOne _ validDual,
    castTypeOne _ validVector, castTypeOne _ validDual,
    (fun y => (projection y : ℂ)), (fun y => (projection y : ℂ)), testState i,
    ?_, ?_, ?_⟩
  · rw [← castTensor]
    exact castFixed _ _ fixedProjection
  · rw [← castTensor]
    exact castFixed _ _ fixedProjection
  · funext w
    simp only [← castTensor]
    rw [coeffQ_eq]
    have h := castCoeff tensorModule startingVector w (testState i)
    simpa only [tensorModule, pairedModule, startingVector, Rat.cast_mul] using h.symm

private theorem inClassifying (i : Fin 46) :
    (fun w => (coeffQ (testState i) w : ℂ)) ∈ classifying := by
  refine ⟨⟨coefficient_mem i, ?_⟩, ?_⟩
  · change (⟨1, 0, 0⟩ : Coefficient).value (2 : ℂ) *
      (coeffQ (testState i) [] : ℂ) + 0 = 0
    simp [(testsInIdeal i).1]
  · change (fun w => (coeffQ (testState i) w : ℂ)) ∈
      (⨅ j, (evaluate (frame j) 2).ker : Submodule ℂ (Word → ℂ))
    rw [Submodule.mem_iInf]
    intro j
    change pairing (fun w => (coeffQ (testState i) w : ℂ)) (frame j) = 0
    simp [castPair, (testsInIdeal i).2 j]

private noncomputable def witness (i : Fin 46) : relations 2 :=
  ⟨quadraticMap 2 (fun w => (coeffQ (testState i) w : ℂ)),
    Submodule.mem_map.mpr ⟨_, inClassifying i, rfl⟩⟩
private def weightCode (i : Fin 46) : ℤ :=
  ![-2019798, -989899, -989899, -1009799, -1009799, 990101, 990101, -1999898, -1979998, 19902, 2019802, 2, 2, 1999902, -19898, 1980002, -2019700, -989801, -989801, 1010099, 1010099, -1009701, -1009701, 990199, 990199, -1999800, -1999800, -1979900, 20000, 20000, 2019900, 2000000, 2000000, -19800, -19800, 1980100, -2019602, -1999702, -1979802, 20098, 2019998, 198, 198, 2000098, -19702, 1980198] i

private def certificateMatrix (i j : Fin 46) : ℚ :=
  match i.val, j.val with
  | 0, 0 => 80 / 1
  | 1, 1 => 10240 / 1
  | 1, 2 => 17408 / 1
  | 2, 1 => 8704 / 1
  | 2, 2 => 5120 / 1
  | 3, 3 => 2560 / 1
  | 3, 4 => 4352 / 1
  | 4, 3 => 2176 / 1
  | 4, 4 => 1280 / 1
  | 5, 5 => -12288 / 1
  | 5, 6 => -1536 / 1
  | 6, 5 => 14336 / 1
  | 6, 6 => 9856 / 1
  | 7, 7 => 128 / 1
  | 8, 8 => 1280 / 1
  | 9, 9 => 2048 / 1
  | 10, 10 => 20480 / 1
  | 11, 11 => -512 / 1
  | 11, 12 => 256 / 1
  | 12, 11 => 256 / 1
  | 12, 12 => 384 / 1
  | 13, 13 => 1024 / 1
  | 14, 14 => 128 / 1
  | 15, 15 => 1280 / 1
  | 16, 16 => -8 / 1
  | 17, 17 => -384 / 1
  | 17, 18 => -3072 / 1
  | 18, 17 => -8704 / 1
  | 18, 18 => -5120 / 1
  | 19, 19 => -34816 / 1
  | 19, 20 => -20480 / 1
  | 20, 19 => -1536 / 1
  | 20, 20 => -12288 / 1
  | 21, 21 => -96 / 1
  | 21, 22 => -768 / 1
  | 22, 21 => -2176 / 1
  | 22, 22 => -1280 / 1
  | 23, 23 => -8704 / 1
  | 23, 24 => -5120 / 1
  | 24, 23 => -384 / 1
  | 24, 24 => -3072 / 1
  | 25, 26 => -32 / 1
  | 26, 25 => -32 / 1
  | 27, 27 => -128 / 1
  | 28, 29 => -512 / 1
  | 29, 28 => -512 / 1
  | 30, 30 => -2048 / 1
  | 31, 31 => -512 / 1
  | 32, 32 => -512 / 1
  | 33, 34 => -32 / 1
  | 34, 33 => -32 / 1
  | 35, 35 => -128 / 1
  | 36, 36 => 20 / 1
  | 37, 37 => 32 / 1
  | 38, 38 => 320 / 1
  | 39, 39 => 512 / 1
  | 40, 40 => 5120 / 1
  | 41, 41 => 64 / 1
  | 41, 42 => -32 / 1
  | 42, 41 => 64 / 1
  | 42, 42 => 96 / 1
  | 43, 43 => 256 / 1
  | 44, 44 => 32 / 1
  | 45, 45 => 320 / 1
  | _, _ => 0

private theorem rowCode (i : Fin 46) :
    (∑ k : Node, tensorModule.weight k (testState i) * (100 : ℤ)^k.val) = weightCode i := by
  fin_cases i <;> decide +kernel

private theorem columnCode (j : Fin 46) :
    (∑ k : Node, expansionWeight (pairExpansion (testColumns j)) k * (100 : ℤ)^k.val) =
      weightCode j := by
  fin_cases j <;> decide +kernel

private def support (i : Fin 46) : Finset (Fin 46) :=
  match i.val with
  | 0 => {0}
  | 1 => {1, 2}
  | 2 => {1, 2}
  | 3 => {3, 4}
  | 4 => {3, 4}
  | 5 => {5, 6}
  | 6 => {5, 6}
  | 7 => {7}
  | 8 => {8}
  | 9 => {9}
  | 10 => {10}
  | 11 => {11, 12}
  | 12 => {11, 12}
  | 13 => {13}
  | 14 => {14}
  | 15 => {15}
  | 16 => {16}
  | 17 => {17, 18}
  | 18 => {17, 18}
  | 19 => {19, 20}
  | 20 => {19, 20}
  | 21 => {21, 22}
  | 22 => {21, 22}
  | 23 => {23, 24}
  | 24 => {23, 24}
  | 25 => {25, 26}
  | 26 => {25, 26}
  | 27 => {27}
  | 28 => {28, 29}
  | 29 => {28, 29}
  | 30 => {30}
  | 31 => {31, 32}
  | 32 => {31, 32}
  | 33 => {33, 34}
  | 34 => {33, 34}
  | 35 => {35}
  | 36 => {36}
  | 37 => {37}
  | 38 => {38}
  | 39 => {39}
  | 40 => {40}
  | 41 => {41, 42}
  | 42 => {41, 42}
  | 43 => {43}
  | 44 => {44}
  | 45 => {45}
  | _ => ∅

private theorem supportCovers (i : Fin 46) :
    ∀ k, k ∉ support i → certificateMatrix i k = 0 := by
  fin_cases i <;> decide +kernel

private theorem codesSupport (i : Fin 46) :
    ∀ j, weightCode i = weightCode j ↔ j ∈ support i := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem verifyMatched (i j : Fin 46) (hj : j ∈ support i) :
    testPairing i j = certificateMatrix i j := by
  fin_cases i <;> fin_cases hj <;> decide +kernel

private theorem verifyEntries (i j : Fin 46) : testPairing i j = certificateMatrix i j := by
  by_cases h : weightCode i = weightCode j
  · exact verifyMatched i j ((codesSupport i j).mp h)
  · have hn : ¬ ∀ r, tensorModule.weight r (testState i) =
        expansionWeight (pairExpansion (testColumns j)) r := by
      intro hw
      apply h
      rw [← rowCode i, ← columnCode j]
      exact Finset.sum_congr rfl (fun k _ => by rw [hw k])
    have hz := pairingZero (pairHomogeneous (testColumns j)) hn
    change testPairing i j = 0 at hz
    rw [hz, supportCovers i j (fun hm => h ((codesSupport i j).mpr hm))]

private theorem sparseInverse (i : Fin 46) :
    ∀ j, (∑ k ∈ support i, certificateMatrix i k * certificateInv k j) =
      (if i = j then 1 else 0 : ℚ) := by
  fin_cases i <;> decide +kernel

private theorem verifyInverse (i j : Fin 46) :
    (∑ k : Fin 46, certificateMatrix i k * certificateInv k j) =
      (if i = j then 1 else 0 : ℚ) := by
  rw [← Finset.sum_subset (Finset.subset_univ (support i))
    (fun k _ hk => by rw [supportCovers i k hk, zero_mul])]
  exact sparseInverse i j

private def selectColumns : (Index → ℂ) →ₗ[ℂ] (Fin 46 → ℂ) :=
  LinearMap.pi fun j => LinearMap.proj (testColumns j)

private theorem enoughRelations : 46 ≤ Module.finrank ℂ (relations 2) := by
  have hc : IsUnit (Matrix.map (certificateMatrix : Matrix (Fin 46) (Fin 46) ℚ) (Rat.castHom ℂ)) := by
    refine isUnit_iff_exists_inv.2 ⟨Matrix.map (certificateInv : Matrix (Fin 46) (Fin 46) ℚ) (Rat.castHom ℂ), ?_⟩
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ k : Fin 46, (certificateMatrix i k : ℂ) * (certificateInv k j : ℂ)) =
      (if i = j then 1 else 0 : ℂ)
    simpa only [Rat.cast_sum, Rat.cast_mul, apply_ite, Rat.cast_zero, Rat.cast_one] using
      congrArg (fun x : ℚ => (x : ℂ)) (verifyInverse i j)
  have he (i j : Fin 46) :
      (selectColumns.comp (relations 2).subtype) (witness i) j =
        (Matrix.map (certificateMatrix : Matrix (Fin 46) (Fin 46) ℚ) (Rat.castHom ℂ)) i j := by
    change pairing (fun w => (coeffQ (testState i) w : ℂ)) (pairExpansion (testColumns j)) =
      (certificateMatrix i j : ℂ)
    rw [castPair]
    exact congrArg (fun a : ℚ => (a : ℂ)) (verifyEntries i j)
  have independent : LinearIndependent ℂ witness :=
    LinearIndependent.of_comp (selectColumns.comp (relations 2).subtype) (by
      have h := Matrix.linearIndependent_rows_iff_isUnit.2 hc
      have eq : (selectColumns.comp (relations 2).subtype) ∘ witness =
          (Matrix.map (certificateMatrix : Matrix (Fin 46) (Fin 46) ℚ) (Rat.castHom ℂ)).row :=
        funext fun i => funext fun j => he i j
      rwa [eq])
  simpa using independent.fintype_card_le_finrank

end OMA.S_arxiv_2610_40076

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_40076.main) := by
  intro h
  have hq : ∀ n : ℕ, 0 < n → (2 : ℂ) ^ n ≠ 1 := by
    intro n hn he
    have hn' : 1 < (2 : ℕ) ^ n := Nat.one_lt_pow (ne_of_gt hn) (by decide)
    exact (ne_of_gt hn') (by exact_mod_cast he)
  have h₂ := (h 2 (by norm_num) hq).1
  have hd := Submodule.finrank_quotient_add_finrank (OMA.S_arxiv_2610_40076.relations 2)
  have hb := OMA.S_arxiv_2610_40076.enoughRelations
  rw [h₂] at hd
  classical
  have hdim : Module.finrank ℂ (OMA.S_arxiv_2610_40076.Index → ℂ) = 81 := by
    simp
  omega
