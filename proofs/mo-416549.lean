import OMAStatements.S_mo_416549

open Set Topology
open scoped OnePoint

theorem OMA.solution : type_of% @OMA.S_mo_416549.main := by
  intro X _ _ _ _ _
  have hNat (a : OnePoint ℕ) : IsOpen ({a} : Set (OnePoint ℕ)) ↔ a ≠ ∞ := by
    induction a using OnePoint.rec with
    | infty =>
      simp only [ne_self_iff_false, iff_false]
      intro h
      have hk := ((OnePoint.isOpen_iff_of_mem' (s := {∞}) (mem_singleton _)).mp h).1
      have hi : IsCompact (univ : Set ℕ) := by simpa using hk
      exact Set.infinite_univ hi.finite_of_discrete
    | coe n =>
      have he : ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) =
          (fun x : ℕ => (x : OnePoint ℕ)) '' {n} := by simp
      rw [he, OnePoint.isOpen_image_coe]
      simp [isOpen_discrete]
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm ∞, fun x => ?_⟩
    have hs : e '' ({x} : Set X) = {e x} := by simp
    have hi : IsOpen ({x} : Set X) ↔ IsOpen ({e x} : Set (OnePoint ℕ)) := by
      constructor
      · intro h
        rw [← hs]
        exact e.isOpenMap _ h
      · intro h
        rw [← hs] at h
        rw [← Set.preimage_image_eq {x} e.injective]
        exact h.preimage e.continuous
    rw [hi, hNat, ← e.apply_symm_apply ∞, e.injective.ne_iff]
    simp
  · rintro ⟨p, hp⟩
    have hi : ({p}ᶜ : Set X).Infinite := (finite_singleton p).infinite_compl
    let : Infinite ({p}ᶜ : Set X) := hi.to_subtype
    obtain ⟨e⟩ : Nonempty (ℕ ≃ ({p}ᶜ : Set X)) := nonempty_equiv_of_countable
    let f : ℕ → X := fun n => (e n).val
    have hf : IsOpenEmbedding f := by
      apply IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
      · exact Subtype.val_injective.comp e.injective
      · intro s _
        rw [image_eq_iUnion]
        exact isOpen_iUnion fun n => isOpen_iUnion fun _ => (hp (f n)).2 (e n).property
    have hr : range f = {p}ᶜ := by
      ext x
      constructor
      · rintro ⟨n, rfl⟩
        exact (e n).property
      · intro hx
        obtain ⟨n, hn⟩ := e.surjective ⟨x, hx⟩
        exact ⟨n, congrArg Subtype.val hn⟩
    exact ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq p f hf.isEmbedding hr).symm⟩
