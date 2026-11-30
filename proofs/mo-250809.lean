import OMAStatements.S_mo_250809
import Mathlib

open ProfiniteGrp.ProfiniteCompletion OMA.S_mo_250809

universe u

private theorem map_word {G H : Type u} [Group G] [Group H] (f : G →* H) (x : ℕ → G)
    (w : List (ℕ × Bool)) : f (evalWord x w) = evalWord (f ∘ x) w := by
  induction w with
  | nil => simp [evalWord]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    cases b <;> simp [evalWord, ih]

private theorem continuous_word {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (w : List (ℕ × Bool)) :
    Continuous (fun x : ℕ → G => evalWord x w) := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    cases b
    · exact (continuous_apply i).mul ih
    · exact (continuous_apply i).inv.mul ih

private theorem dense_verbal {G H : Type u} [Group G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (f : G →* H) (hf : DenseRange f)
    (words : Set (List (ℕ × Bool))) :
    ((Subgroup.closure (wordValues words : Set G)).map f).topologicalClosure =
      (Subgroup.closure (wordValues words : Set H)).topologicalClosure := by
  rw [MonoidHom.map_closure]
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_, ⟨w, hw, x, rfl⟩, rfl⟩
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      ⟨w, hw, f ∘ x, (map_word f x w).symm⟩)
  · apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨w, hw, x, rfl⟩
    let D : Set (ℕ → H) := Set.range (fun a : ℕ → G => f ∘ a)
    have hD : Dense D := DenseRange.piMap (fun _ : ℕ => hf)
    have hx : x ∈ closure D := hD x
    have hc := image_closure_subset_closure_image (s := D) (continuous_word w)
      (Set.mem_image_of_mem (fun a => evalWord a w) hx)
    apply closure_mono _ hc
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact Subgroup.subset_closure ⟨evalWord a w, ⟨w, hw, a, rfl⟩, map_word f a w⟩

theorem OMA.solution : type_of% @OMA.S_mo_250809.main := by
  intro G words
  have heq := dense_verbal (eta G).hom (denseRange (G := G)) words
  refine ⟨heq, ?_⟩
  intro e he he'
  have heq' : completedVerbal G words = _ := heq
  rw [heq']
  let V := Subgroup.closure (wordValues words : Set (completion G))
  have hmap : ∀ a : completion G ≃* completion G, V.map a.toMonoidHom ≤ V := by
    intro a
    rw [MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_, ⟨w, hw, x, rfl⟩, rfl⟩
    exact Subgroup.subset_closure ⟨w, hw, a ∘ x, (map_word a.toMonoidHom x w).symm⟩
  have hpres (a : completion G ≃* completion G) (ha : Continuous a) :
      V.topologicalClosure.map a.toMonoidHom ≤ V.topologicalClosure := by
    rintro _ ⟨x, hx, rfl⟩
    apply closure_mono _ (image_closure_subset_closure_image ha (Set.mem_image_of_mem a hx))
    rintro _ ⟨y, hy, rfl⟩
    exact hmap a ⟨y, hy, rfl⟩
  apply le_antisymm (hpres e he)
  intro x hx
  exact ⟨e.symm x, hpres e.symm he' ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
