import OMAStatements.S_mo_414229

open OMA.S_mo_414229
open scoped BigOperators

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_414229.main := by
  intro X S f p
  rintro ⟨U, hp, hU⟩
  let V := U.toScheme
  let v : V ⟶ S := U.ι ≫ f
  have : Etale v := hU
  let i : pullback v v ⟶ pullback f v :=
    pullback.map v v f v U.ι (𝟙 V) (𝟙 S) (Category.comp_id v) (by simp)
  have hi : IsOpenImmersion i := by dsimp [i]; infer_instance
  let s := pullback.diagonal v ≫ i
  have hfst : s ≫ pullback.fst f v = U.ι := by
    dsimp only [s, i, pullback.map]
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.diagonal_fst, Category.id_comp]
  have hsnd : s ≫ pullback.snd f v = 𝟙 V := by
    dsimp only [s, i, pullback.map]
    rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.diagonal_snd, Category.id_comp]
  exact ⟨V, v, ⟨p, hp⟩, s, hU, rfl, inferInstance, hsnd, by rw [hfst]; rfl⟩
