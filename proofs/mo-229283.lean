import OMAStatements.S_mo_229283

open OMA.S_mo_229283
open scoped BigOperators

open Submodule
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_229283.main := by
  intro R P _ _ _ _ _ _ _ x m u hx hu
  let C : Submodule R P := liftSpan u
  let D : Submodule R P := Ideal.span {x} • (⊤ : Submodule R P)
  change Submodule.span R (Set.range (fun i => D.mkQ (u i))) = ⊤ at hu
  have hmap : C.map D.mkQ = ⊤ := by
    change (Submodule.span R (Set.range u)).map D.mkQ = ⊤
    rw [Submodule.map_span, ← Set.range_comp]
    exact hu
  have hsup : (⊤ : Submodule R P) ≤ C ⊔ D := by
    rw [sup_comm, (Submodule.map_mkQ_eq_top D C).1 hmap]
  obtain ⟨r, hr, hkill⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := Ideal.span {x}) (Module.Finite.fg_top (R := R) (M := P)) le_rfl hsup
  have hr0 : r ≠ 0 := by
    intro hz
    have hm : (-1 : R) ∈ Ideal.span {x} := by simpa [hz] using hr
    have hone : (1 : R) ∈ Ideal.span {x} := by simpa using (Ideal.span {x}).neg_mem hm
    exact hx.not_isUnit (Ideal.span_singleton_eq_top.mp (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one))
  have hrp (p : P) : r • p ∈ C := hkill (Submodule.smul_mem_pointwise_smul p r ⊤ Submodule.mem_top)
  have mk_eq_zero (p : P) : C.mkQ p = 0 ↔ p ∈ C := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  constructor
  · refine ⟨fun h _ _ _ _ => h.symm ▸ Submodule.mem_top, ?_⟩
    intro h
    exact eq_top_iff'.mpr (fun p => h r p hr0 (hrp p))
  · constructor
    · intro h
      change C = ⊤ at h
      refine ⟨Unit, 0, ?_⟩
      intro a b _
      obtain ⟨a, rfl⟩ := C.mkQ_surjective a
      obtain ⟨b, rfl⟩ := C.mkQ_surjective b
      have ha : C.mkQ a = 0 := (mk_eq_zero _).mpr (by rw [h]; exact Submodule.mem_top)
      have hb : C.mkQ b = 0 := (mk_eq_zero _).mpr (by rw [h]; exact Submodule.mem_top)
      exact ha.trans hb.symm
    · rintro ⟨ι, f, hf⟩
      apply eq_top_iff'.mpr
      intro p
      apply (mk_eq_zero _).mp
      apply hf
      ext i
      have h : r • C.mkQ p = 0 := by
        rw [← map_smul]
        exact (mk_eq_zero _).mpr (hrp p)
      have hfzero := congrArg (fun a => (f a) i) h
      simp only [map_smul, map_zero, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hfzero
      simpa using (mul_eq_zero.mp hfzero).resolve_left hr0
