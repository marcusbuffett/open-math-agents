import OMAStatements.S_mo_182399

open OMA.S_mo_182399
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits SSet Simplicial MonoidalCategory

private noncomputable def productHomotopy {I : Type} {A B : I → SSet.{0}}
    {f g : ∀ i, A i ⟶ B i} (h : ∀ i, SSet.Homotopy (f i) (g i)) :
    SSet.Homotopy (Limits.Pi.map f) (Limits.Pi.map g) where
  h := Limits.Pi.lift (fun i => (Limits.Pi.π A i ▷ Δ[1]) ≫ (h i).h)
  h₀ := by
    apply Limits.Pi.hom_ext
    intro i
    change _ = Limits.Pi.map f ≫ Limits.Pi.π B i
    simp only [Category.assoc, Limits.Pi.lift_π, Limits.Pi.map_π,
      ι₀_comp_assoc, SSet.Homotopy.h₀]
  h₁ := by
    apply Limits.Pi.hom_ext
    intro i
    change _ = Limits.Pi.map g ≫ Limits.Pi.π B i
    simp only [Category.assoc, Limits.Pi.lift_π, Limits.Pi.map_π,
      ι₁_comp_assoc, SSet.Homotopy.h₁]
  rel := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim x.1.2

theorem OMA.solution : type_of% @OMA.S_mo_182399.main := by
  classical
  intro I X Y hy he
  choose f g hfg hgf using he
  refine ⟨?_, Limits.Pi.map f, Limits.Pi.map g, ?_, ?_⟩
  · apply SSet.KanComplex.iff.mpr
    intro n i p hp
    have hcompat (j : I) : horn.IsCompatible (fun k hk => p k hk ≫ Limits.Pi.π Y j) := by
      have h := horn.IsCompatible.of_hom (hp.desc ≫ Limits.Pi.π Y j)
      simpa only [← Category.assoc, hp.ι_desc] using h
    choose q hq using fun j => (SSet.KanComplex.iff.mp (hy j)) _ (hcompat j)
    refine ⟨Limits.Pi.lift q, fun j hj => ?_⟩
    apply Limits.Pi.hom_ext
    intro k
    simp only [Category.assoc, Limits.Pi.lift_π, hq k j hj]
  · rw [Limits.Pi.map_comp_map, ← Limits.Pi.map_id]
    exact ⟨productHomotopy (fun i => (hfg i).some)⟩
  · rw [Limits.Pi.map_comp_map, ← Limits.Pi.map_id]
    exact ⟨productHomotopy (fun i => (hgf i).some)⟩
