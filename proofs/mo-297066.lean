import OMAStatements.S_mo_297066

open Set OMA.S_mo_297066

theorem OMA.solution : type_of% @OMA.S_mo_297066.main := by
  let a : P₂ := {∅}
  let b : P₂ := {univ}
  let c : P₂ := {∅, univ}
  have hn : (univ : P₁) ≠ ∅ := univ_nonempty.ne_empty
  have hab : a ≠ b := by
    intro h
    exact hn (singleton_injective h).symm
  have hu : ({()} : P₁) = univ := by
    ext u
    cases u
    simp
  refine ⟨{∅, b}, {a, b}, {c}, ?_, ?_, ?_, ?_⟩
  · simp [a, b, faceZeroTwo, faceOneTwo, faceZeroOne, image_insert_eq]
    ext u
    simp only [mem_insert_iff, mem_singleton_iff, or_comm]
  · simp [b, c, faceZeroTwo, faceTwoTwo, faceOneOne, image_insert_eq, hu]
  · simp [a, b, c, faceTwoTwo, faceOneOne, image_insert_eq]
  · rintro ⟨t, h₀, h₂, h₃⟩
    have hvEq : ∀ v ∈ t, v = {∅, b} := by
      intro v hv
      have hsub : v ⊆ {∅, b} := by
        intro w hw
        rw [← h₀]
        exact mem_sUnion.mpr ⟨v, hv, hw⟩
      have himg : faceTwoTwo v = c := by
        have hvImage : faceTwoTwo v ∈ faceThreeThree t := ⟨v, hv, rfl⟩
        rw [h₃, mem_singleton_iff] at hvImage
        exact hvImage
      have h0v : (∅ : P₂) ∈ v := by
        have hw : (∅ : P₁) ∈ faceTwoTwo v := by simp [himg, c]
        obtain ⟨w, hmem, hface⟩ := hw
        rcases mem_insert_iff.mp (hsub hmem) with rfl | he
        · exact hmem
        · rw [mem_singleton_iff.mp he] at hface
          simp [faceOneOne, b, hu, hn] at hface
      have hbv : b ∈ v := by
        have hw : (univ : P₁) ∈ faceTwoTwo v := by simp [himg, c]
        obtain ⟨w, hmem, hface⟩ := hw
        rcases mem_insert_iff.mp (hsub hmem) with rfl | he
        · simp [faceOneOne, Ne.symm hn] at hface
        · simpa only [mem_singleton_iff.mp he] using hmem
      exact Subset.antisymm hsub (insert_subset h0v (singleton_subset_iff.mpr hbv))
    have hall : ∀ u ∈ faceTwoThree t, ∀ v ∈ faceTwoThree t, u = v := by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
      rw [hvEq v hv, hvEq w hw]
    exact hab (hall a (by simp [h₂]) b (by simp [h₂]))
