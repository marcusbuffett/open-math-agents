import OMAStatements.S_mo_470992

open Set

theorem OMA.solution : type_of% @OMA.S_mo_470992.main := by
  let p : Fin 3 → Bool := fun i => decide (i = 0)
  have hp : Function.Surjective p := by
    intro b
    cases b
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  let r : Fin 3 → Bool := fun i => !(p i)
  have hr : Function.Surjective r := by
    intro b
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  refine ⟨p, id, CompleteLatticeHom.setPreimage r, hp, Function.surjective_id,
    Set.preimage_injective.mpr hr, ?_⟩
  rintro ⟨k, hk, hfactor⟩
  have hpair : r ⁻¹' ({true} : Set Bool) = ({1, 2} : Set (Fin 3)) := by
    ext i
    fin_cases i <;> norm_num [p, r, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  have hsingle : p ⁻¹' ({true} : Set Bool) = ({0} : Set (Fin 3)) := by
    ext i
    simp [p]
  have himage := hfactor ({true} : Set Bool)
  change k (r ⁻¹' ({true} : Set Bool)) = p ⁻¹' ({true} : Set Bool) at himage
  rw [hpair, hsingle] at himage
  have hsub (i : Fin 3) (hi : i ∈ ({1, 2} : Set (Fin 3))) :
      k {i} ⊆ ({0} : Set (Fin 3)) := by
    rw [← himage]
    exact (OrderHomClass.monotone k) (by simpa using hi)
  have hzero (i : Fin 3) (hi : i ∈ ({1, 2} : Set (Fin 3))) : 0 ∈ k {i} := by
    have hne : k {i} ≠ ∅ := by
      intro he
      have : ({i} : Set (Fin 3)) = ∅ := hk (he.trans (map_bot k).symm)
      simp at this
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hx0 : x = 0 := Set.mem_singleton_iff.mp (hsub i hi hx)
    simpa [hx0] using hx
  have hd : ({1} : Set (Fin 3)) ⊓ {2} = ⊥ := by
    ext i
    simp
  have hmem : 0 ∈ k ({1} : Set (Fin 3)) ⊓ k ({2} : Set (Fin 3)) :=
    ⟨hzero 1 (by decide), hzero 2 (by decide)⟩
  rw [← map_inf, hd, map_bot] at hmem
  exact hmem
