import OMAStatements.S_mo_384994

open OMA.S_mo_384994
open scoped BigOperators

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_384994.main := by
  intro X S f Z hZ
  constructor
  · rintro ⟨W, hW, heq⟩
    obtain ⟨x, hx⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents _ hZ)
    exact ⟨x, W, hx, hW, heq ▸ hx.image f.continuous⟩
  · rintro ⟨x, W, hx, hW, hfx⟩
    exact ⟨W, hW, (hx.image f.continuous).def.symm.trans hfx.def⟩
