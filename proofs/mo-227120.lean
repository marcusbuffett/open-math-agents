import OMAStatements.S_mo_227120
import Mathlib

open Finset OMA.S_mo_227120

private theorem rectangle_mem {A B : Type*} [DecidableEq A] [DecidableEq B]
    {points : Finset (A × B)} {a : Finset A} {b : Finset B}
    (hne : (a ×ˢ b).Nonempty) (hs : a ×ˢ b ⊆ points) :
    a ×ˢ b ∈ rectangles points := by
  obtain ⟨⟨x, y⟩, hxy⟩ := hne
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(a, b), mem_product.mpr ⟨?_, ?_⟩, rfl⟩,
    ⟨⟨_, hxy⟩, hs⟩⟩
  · exact mem_powerset.mpr fun z hz => mem_image.mpr ⟨(z, y), hs (mem_product.mpr ⟨hz, hy⟩), rfl⟩
  · exact mem_powerset.mpr fun z hz => mem_image.mpr ⟨(x, z), hs (mem_product.mpr ⟨hx, hz⟩), rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_227120.main := by
  intro A B _ _ points partition
  let singletons : Finset (Finset (A × B)) := points.image (fun p => {p})
  have hsub : singletons ⊆ rectangles points := by
    intro r hr
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp hr
    rw [← singleton_product_singleton]
    apply rectangle_mem
    · simp
    · simpa using hp
  have hfeasible : feasible points partition singletons := by
    constructor
    · ext p
      constructor
      · intro hp
        obtain ⟨r, hr, hpr⟩ := mem_biUnion.mp hp
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
        exact (mem_singleton.mp hpr).symm ▸ hq
      · intro hp
        exact mem_biUnion.mpr ⟨{p}, mem_image.mpr ⟨p, hp, rfl⟩, mem_singleton_self p⟩
    · intro _ r hr s hs hne
      obtain ⟨a, _, rfl⟩ := mem_image.mp hr
      obtain ⟨b, _, rfl⟩ := mem_image.mp hs
      exact disjoint_singleton.mpr (fun hab => hne (hab ▸ rfl))
  have hnon : (sizes points partition).Nonempty :=
    ⟨singletons.card, mem_image.mpr ⟨singletons, mem_filter.mpr
      ⟨mem_powerset.mpr hsub, hfeasible⟩, rfl⟩⟩
  rw [minimum, dif_pos hnon]
  obtain ⟨family, hf, hc⟩ := mem_image.mp (min'_mem _ hnon)
  refine ⟨⟨family, mem_powerset.mp (mem_filter.mp hf).1, (mem_filter.mp hf).2, hc⟩, ?_⟩
  intro candidate hrect hcover
  apply min'_le
  apply mem_image.mpr
  refine ⟨candidate, mem_filter.mpr ⟨mem_powerset.mpr ?_, hcover⟩, rfl⟩
  intro r hr
  obtain ⟨hne, a, b, rfl⟩ := hrect r hr
  apply rectangle_mem hne
  intro p hp
  rw [← hcover.1]
  exact mem_biUnion.mpr ⟨_, hr, hp⟩
