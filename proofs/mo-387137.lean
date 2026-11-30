import OMAStatements.S_mo_387137
import Mathlib

open OMA.S_mo_387137

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

variable {V : Type*} [Category V] [MonoidalCategory V] [HasInitial V]
variable {S : Type*} [DecidableEq S]

private noncomputable def homObj (V : Type*) [Category V] [MonoidalCategory V] [HasInitial V]
    (x y : S) : V :=
  if x = y then 𝟙_ V else ⊥_ V

private noncomputable def initialHom {x y : S} (h : x ≠ y) : IsInitial (homObj V x y) := by
  simpa only [homObj, if_neg h] using (initialIsInitial (C := V))

private noncomputable def tensorInitialLeft (absorb : ∀ X : V, IsInitial ((⊥_ V) ⊗ X))
    {X Y : V} (h : IsInitial X) : IsInitial (X ⊗ Y) :=
  (absorb Y).ofIso (tensorIso (initialIsInitial.uniqueUpToIso h) (Iso.refl Y))

private noncomputable def tensorInitialRight (absorb : ∀ X : V, IsInitial (X ⊗ (⊥_ V)))
    {X Y : V} (h : IsInitial Y) : IsInitial (X ⊗ Y) :=
  (absorb X).ofIso (tensorIso (Iso.refl X) (initialIsInitial.uniqueUpToIso h))

private def diagonalId {X : V} (h : X = 𝟙_ V) : 𝟙_ V ⟶ X := by
  subst X
  exact 𝟙 _

private def diagonalComp {X : V} (h : X = 𝟙_ V) : X ⊗ X ⟶ X := by
  subst X
  exact (λ_ (𝟙_ V)).hom

private noncomputable def identity (x : S) : 𝟙_ V ⟶ homObj V x x :=
  diagonalId (if_pos rfl)

private noncomputable def compose
    (absorbL : ∀ X : V, IsInitial ((⊥_ V) ⊗ X))
    (absorbR : ∀ X : V, IsInitial (X ⊗ (⊥_ V))) (x y z : S) :
    homObj V x y ⊗ homObj V y z ⟶ homObj V x z := by
  by_cases hxy : x = y
  · subst y
    by_cases hxz : x = z
    · subst z
      exact diagonalComp (if_pos rfl)
    · exact (tensorInitialRight absorbR (initialHom hxz)).to _
  · exact (tensorInitialLeft absorbL (initialHom hxy)).to _

omit [HasInitial V] in
private theorem diagonalIdComp {X : V} (h : X = 𝟙_ V) :
    (λ_ X).inv ≫ diagonalId h ▷ X ≫ diagonalComp h = 𝟙 X := by
  subst X
  simp [diagonalId, diagonalComp]

omit [HasInitial V] in
private theorem diagonalCompId {X : V} (h : X = 𝟙_ V) :
    (ρ_ X).inv ≫ X ◁ diagonalId h ≫ diagonalComp h = 𝟙 X := by
  subst X
  simp [diagonalId, diagonalComp]
  monoidal_coherence

omit [HasInitial V] in
private theorem diagonalAssoc {X : V} (h : X = 𝟙_ V) :
    (α_ X X X).inv ≫ diagonalComp h ▷ X ≫ diagonalComp h =
      X ◁ diagonalComp h ≫ diagonalComp h := by
  subst X
  simp only [diagonalComp]
  monoidal_coherence

theorem OMA.solution : type_of% @OMA.S_mo_387137.main := by
  intro V _ _ _ absorbL absorbR S
  classical
  let C : EnrichedCategory V S :=
    { Hom := homObj V
      id := identity
      comp := compose absorbL absorbR
      id_comp := by
        intro x y
        by_cases h : x = y
        · subst y
          simpa only [identity, compose, dif_pos (True.intro)] using
            (diagonalIdComp (X := homObj V x x) (if_pos rfl))
        · exact (initialHom h).hom_ext _ _
      comp_id := by
        intro x y
        by_cases h : x = y
        · subst y
          simpa only [identity, compose, dif_pos (True.intro)] using
            (diagonalCompId (X := homObj V x x) (if_pos rfl))
        · exact (initialHom h).hom_ext _ _
      assoc := by
        intro w x y z
        by_cases hwx : w = x
        · subst x
          by_cases hwy : w = y
          · subst y
            by_cases hwz : w = z
            · subst z
              simpa only [compose, dif_pos (True.intro)] using
                (diagonalAssoc (X := homObj V w w) (if_pos rfl))
            · exact (tensorInitialRight absorbR
                (tensorInitialRight absorbR (initialHom hwz))).hom_ext _ _
          · exact (tensorInitialRight absorbR
              (tensorInitialLeft absorbL (initialHom hwy))).hom_ext _ _
        · exact (tensorInitialLeft absorbL (initialHom hwx)).hom_ext _ _ }
  exact ⟨C, fun x => if_pos rfl, fun x y h => if_neg h⟩
