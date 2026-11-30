import OMAStatements.S_mo_497810

open OMA.S_mo_497810

theorem OMA.solution : type_of% @OMA.S_mo_497810.main := by
  intro Γ H L I J _ _ _ _ _ b c ρ Ad hd hr he v
  constructor
  · intro hv
    have hf (g : H) (j : J) : b.repr (Ad g v) j = b.repr v j := by
      obtain ⟨p, hp⟩ := hr v j
      have hz := hd (p - MvPolynomial.C (b.repr v j)) (by
        intro γ
        simp [hp, hv γ])
      have h := hz g
      simpa [hp, sub_eq_zero] using h
    have hbr (y : L) : ⁅y, v⁆ = 0 := by
      obtain ⟨e, h⟩ := he y
      apply b.repr.injective
      ext j
      have hd := h v j
      have hc : (fun t => b.repr (Ad (e t) v) j) = fun _ => b.repr v j :=
        funext fun t => hf (e t) j
      rw [hc] at hd
      simpa using hd.unique (hasDerivAt_const _ _)
    have hm : v ∈ LieAlgebra.center ℝ L :=
      (LieModule.mem_maxTrivSubmodule ℝ L L v).mpr hbr
    simpa using hm
  · rintro rfl γ
    exact map_zero _
