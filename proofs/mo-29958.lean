import OMAStatements.S_mo_29958

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_29958.main := by
  intro E F _ _ _ _ _ _ A C S v eigenvalue
  have hv : S.orthogonalProjectionOnto (eigenvalue • (v : E)) = eigenvalue • v := by
    rw [map_smul]
    congr 1
    exact S.orthogonalProjectionOnto_mem_subspace_eq_self v
  have hres : S.orthogonalProjectionOnto (A v) = eigenvalue • v ↔
      A v - eigenvalue • (v : E) ∈ C.adjoint.range := by
    rw [← C.orthogonal_ker]
    change _ ↔ A v - eigenvalue • (v : E) ∈ Sᗮ
    rw [← S.orthogonalProjectionOnto_eq_zero_iff, map_sub, hv, sub_eq_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hres]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [map_neg, hm]
      abel
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [map_neg, ← hm]
      abel
  · intro he
    rw [he, hv]
  · intro hmem hproj
    have ha : S.orthogonalProjectionOnto (A v) = (⟨A v, hmem⟩ : S) :=
      S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A v, hmem⟩
    exact congrArg Subtype.val (ha.symm.trans hproj)
