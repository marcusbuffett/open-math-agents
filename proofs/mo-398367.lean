import OMAStatements.S_mo_398367

open OMA.S_mo_398367
open scoped BigOperators

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_398367.main := by
  classical
  intro E _ _ X _ x₀ _ m _
  let s : Set E := Set.range fun x : X => x.1 - x₀.1
  have fg : (Submodule.span ℝ s).FG := (Submodule.fg_iff_finiteDimensional _).mpr inferInstance
  obtain ⟨t, ht⟩ := fg
  have hts : (t : Set E) ⊆ Submodule.span ℝ s := ht ▸ Submodule.subset_span
  obtain ⟨u, hu, htu⟩ := Submodule.subset_span_finite_of_subset_span hts
  have hspan : Submodule.span ℝ s ≤ Submodule.span ℝ (u : Set E) := by
    rw [← ht]
    exact Submodule.span_le.mpr htu
  let pts : u → X := fun i => Classical.choose (hu i.property)
  have hpts (i : u) : (pts i).1 - x₀.1 = i.1 :=
    Classical.choose_spec (hu i.property)
  let e := Fintype.equivFin u
  let p (i : Fin (Fintype.card u + 3)) : X :=
    if h : i.val < Fintype.card u then pts (e.symm ⟨i.val, h⟩) else x₀
  refine ⟨_, by omega, p, ?_⟩
  have hp₀ : p ⟨Fintype.card u, by omega⟩ = x₀ := by simp [p]
  have hp (i : u) : p ⟨(e i).val, by have := (e i).isLt; omega⟩ = pts i := by
    unfold p
    rw [dif_pos (e i).isLt]
    exact congrArg pts (e.symm_apply_apply i)
  suffices hbad : {x : X | ∃ y : X, y ≠ x ∧ ∀ i, dist x (p i) = dist y (p i)} = ∅ by
    rw [hbad]
    exact m.empty
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨y, hne, hdist⟩
  have hbase : ‖x.1 - x₀.1‖ = ‖y.1 - x₀.1‖ := by
    simpa only [hp₀, Subtype.dist_eq, dist_eq_norm] using hdist ⟨Fintype.card u, by omega⟩
  have hinner (v : E) (hv : v ∈ (u : Set E)) : ⟪x.1 - y.1, v⟫ = 0 := by
    let i : u := ⟨v, hv⟩
    have hd : ‖x.1 - (pts i).1‖ = ‖y.1 - (pts i).1‖ := by
      simpa only [hp, Subtype.dist_eq, dist_eq_norm] using
        hdist ⟨(e i).val, by have := (e i).isLt; omega⟩
    have hx : x.1 - (pts i).1 = (x.1 - x₀.1) - v := by
      have hi : (pts i).1 - x₀.1 = v := hpts i
      rw [← hi]
      abel
    have hy : y.1 - (pts i).1 = (y.1 - x₀.1) - v := by
      have hi : (pts i).1 - x₀.1 = v := hpts i
      rw [← hi]
      abel
    rw [hx, hy] at hd
    have hsq := congrArg (fun r : ℝ => r ^ 2) hd
    rw [norm_sub_sq_real (x.1 - x₀.1) v, norm_sub_sq_real (y.1 - x₀.1) v, hbase] at hsq
    have hsub : x.1 - y.1 = (x.1 - x₀.1) - (y.1 - x₀.1) := by abel
    rw [hsub, inner_sub_left]
    linarith
  have hmem : x.1 - y.1 ∈ Submodule.span ℝ (u : Set E) := by
    apply hspan
    simpa using (Submodule.span ℝ s).sub_mem
      (Submodule.subset_span (Set.mem_range_self x))
      (Submodule.subset_span (Set.mem_range_self y))
  have hzero : ⟪x.1 - y.1, x.1 - y.1⟫ = 0 := by
    refine Submodule.span_induction (p := fun v _ => ⟪x.1 - y.1, v⟫ = 0) (fun v hv => hinner v hv) ?_ ?_ ?_ hmem
    · simp
    · intro a b _ _ ha hb
      simp [inner_add_right, ha, hb]
    · intro r a _ ha
      simp [inner_smul_right, ha]
  exact hne (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm)
