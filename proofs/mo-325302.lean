import OMAStatements.S_mo_325302

open OMA.S_mo_325302
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_325302.main := by
  classical
  intro k A _ _ _ _
  let _ : IsArtinianRing A := isArtinian_of_tower k inferInstance
  let _ : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  have hfin : IsFiniteLength A A :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨s, hbot, htop⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfin
  have hsimple (i : Fin s.length) :
      IsSimpleModule A (s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype) :=
    (covBy_iff_quot_is_simple (s.step i).le).mp (s.step i)
  have hsupp (i : Fin s.length) : ∃ x : MaximalSpectrum A, Nonempty
      ((s i.succ ⧸ (s i.castSucc).comap (s i.succ).subtype) ≃ₗ[A] A ⧸ x.asIdeal) := by
    obtain ⟨I, hI, he⟩ := isSimpleModule_iff_quot_maximal.mp (hsimple i)
    exact ⟨⟨I, hI⟩, he⟩
  choose x hx using hsupp
  refine ⟨Finset.univ, s, x, fun _ => Finset.mem_univ _, hbot, htop, hx, ?_⟩
  let d (i : Fin (s.length + 1)) := Module.finrank k (s i)
  let f (p : MaximalSpectrum A) := Module.finrank k (A ⧸ p.asIdeal)
  have hstep (i : Fin s.length) : f (x i) + d i.castSucc = d i.succ := by
    let inc : s i.castSucc →ₗ[A] s i.succ := Submodule.inclusion (s.step i).le
    have hr : inc.range = (s i.castSucc).comap (s i.succ).subtype :=
      Submodule.range_inclusion _ _ _
    let e : (s i.succ ⧸ inc.range) ≃ₗ[A] A ⧸ (x i).asIdeal :=
      hr ▸ Classical.choice (hx i)
    let g : s i.castSucc →ₗ[k] s i.succ := inc.restrictScalars k
    have hgr : g.range = inc.range.restrictScalars k := rfl
    have hq : Module.finrank k (s i.succ ⧸ g.range) = f (x i) := by
      rw [hgr]
      exact (e.restrictScalars k).finrank_eq
    have hfr : Module.finrank k g.range = d i.castSucc :=
      (LinearEquiv.ofInjective g (Submodule.inclusion_injective (s.step i).le)).finrank_eq.symm
    have h := g.range.finrank_quotient_add_finrank
    rw [hq, hfr] at h
    exact h
  have hsum : (∑ i, f (x i)) = Module.finrank k A := by
    have h : (∑ i, (f (x i) + d i.castSucc)) = ∑ i : Fin s.length, d i.succ :=
      Finset.sum_congr rfl (fun i _ => hstep i)
    rw [Finset.sum_add_distrib] at h
    have htotal := (Fin.sum_univ_castSucc d).symm.trans (Fin.sum_univ_succ d)
    have hhead : d 0 = 0 := by
      change Module.finrank k (s 0) = 0
      rw [show s 0 = ⊥ from hbot]
      exact finrank_bot k A
    have hlast : d (Fin.last s.length) = Module.finrank k A := by
      change Module.finrank k (s (Fin.last s.length)) = _
      rw [show s (Fin.last s.length) = ⊤ from htop]
      exact finrank_top k A
    omega
  rw [← hsum]
  change ∑ i, f (x i) = ∑ p, residueMultiplicity x p * f p
  unfold residueMultiplicity
  simp_rw [← Nat.nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp
