import OMAStatements.S_mo_424268
import Mathlib

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex

private abbrev Z := ModuleCat.of ℤ ℤ

private def testComplex : CochainComplex (ModuleCat ℤ) ℤ where
  X _ := Z
  d i j := if i = 0 ∧ j = 1 then 𝟙 Z else 0
  shape i j h := by
    split_ifs with hij
    · obtain ⟨rfl, rfl⟩ := hij
      exact False.elim (h (by decide))
    · rfl
  d_comp_d' i j k _ _ := by
    by_cases h : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [h]

private def entry (p q i j : ℤ) : testComplex.X i ⟶ testComplex.X j :=
  if i = p ∧ j = q then 𝟙 Z else 0

private theorem entryShape {p q : ℤ} (h : (ComplexShape.up ℤ).Rel q p)
    (i j : ℤ) (hij : ¬ (ComplexShape.up ℤ).Rel j i) :
    entry p q i j = 0 := by
  unfold entry
  split_ifs with he
  · obtain ⟨rfl, rfl⟩ := he
    exact False.elim (hij h)
  · simp [he]

theorem OMA.solution : type_of% @OMA.S_mo_424268.main := by
  intro interchange
  let α := Homotopy.nullHomotopy (entry 2 1) (entryShape (by decide))
  let β := Homotopy.nullHomotopy (entry 1 0) (entryShape (by decide))
  have hf : (Homotopy.nullHomotopicMap (entry 2 1)).f 2 = 0 := by
    change dNext 2 (entry 2 1) + prevD 2 (entry 2 1) = 0
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 2 3 by decide),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel 1 2 by decide)]
    simp [testComplex, entry, ComplexShape.up]
    change (0 : Z ⟶ Z) ≫ 0 + _ = _
    simp <;> rfl
  have hg : (Homotopy.nullHomotopicMap (entry 1 0)).f 1 = 𝟙 Z := by
    change dNext 1 (entry 1 0) + prevD 1 (entry 1 0) = 𝟙 Z
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 1 2 by decide),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide)]
    simp [testComplex, entry, ComplexShape.up]
    change (0 : Z ⟶ Z) ≫ 0 + _ = _
    simp
  have he := interchange testComplex testComplex testComplex _ _ _ _ α β
  have h := congrArg (fun η => Homotopy.hom η 2 1) he
  have hid : (𝟙 Z : Z ⟶ Z) = 0 := by
    simp [α, β, hf, hg, entry] at h
    change (𝟙 Z : Z ⟶ Z) ≫ 𝟙 Z = 𝟙 Z ≫ 0 at h
    rw [id_comp, comp_zero] at h
    exact h
  have hval := congrArg (fun m : Z ⟶ Z => m (1 : ℤ)) hid
  norm_num at hval
