import OMAStatements.S_mo_206792
import Mathlib

open OMA.S_mo_206792

open CategoryTheory
universe u v

theorem OMA.solution : type_of% @OMA.S_mo_206792.main := by
  intro O _
  let A := Σ x : O, Σ y : O, x ⟶ y
  let comp (f g : A) (h : f.2.1 = g.1) : A :=
    ⟨f.1, g.2.1, f.2.2 ≫ (eqToHom h ≫ g.2.2)⟩
  let S : SpanMonad O A :=
    { src := fun f => f.1
      tgt := fun f => f.2.1
      unit := fun x => ⟨x, x, 𝟙 x⟩
      mul := comp
      src_unit := fun _ => rfl
      tgt_unit := fun _ => rfl
      src_mul := fun _ _ _ => rfl
      tgt_mul := fun _ _ _ => rfl
      unit_mul := by rintro ⟨x, y, f⟩; simp [comp]
      mul_unit := by rintro ⟨x, y, f⟩; simp [comp]
      assoc := by
        rintro ⟨x, y, f⟩ ⟨y', z, g⟩ ⟨z', w, k⟩ h j
        cases h
        cases j
        simp [comp] }
  let e (x y : O) : (x ⟶ y) ≃ S.Hom x y :=
    { toFun := fun f => ⟨⟨x, y, f⟩, rfl, rfl⟩
      invFun := fun f => eqToHom f.2.1.symm ≫ f.1.2.2 ≫ eqToHom f.2.2
      left_inv := by intro f; simp [S]
      right_inv := by
        rintro ⟨⟨a, b, f⟩, h₁, h₂⟩
        change a = x at h₁
        change b = y at h₂
        cases h₁
        cases h₂
        apply Subtype.ext
        simp [S] }
  refine ⟨A, S, e, fun _ => rfl, ?_⟩
  intro x y z f g
  change (⟨x, z, f ≫ g⟩ : A) = comp ⟨x, y, f⟩ ⟨y, z, g⟩ rfl
  simp [comp]
