import OMAStatements.S_arxiv_1909_00689

open Filter Set OMA.S_arxiv_1909_00689
open scoped Topology
variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

private theorem noProjections (D : CurlTraceGraph V B) : ¬ HasGalerkinProjections D := by
  rintro ⟨X, _, _, p, _, _, hFinite, hApprox, _, hRange, -, -, -, -, -, -, hComm⟩
  -- The projected zero-trace fields lie in a finite-dimensional closed
  -- subspace. Continuity in the volume norm extends this to every field.
  have hVanishing (n : ℕ) (v : D.domain) (hv : v ∈ X n) : D.trace v = 0 := by
    let K : Submodule ℂ V := (LinearMap.ker D.trace).map D.domain.subtype
    let F : Submodule ℂ V := (X n ⊓ LinearMap.ker D.trace).map D.domain.subtype
    have : Module.Finite ℂ (X n) := hFinite n
    have : Module.Finite ℂ (X n ⊓ LinearMap.ker D.trace : Submodule ℂ D.domain) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
    have : Module.Finite ℂ F := Module.Finite.map _ _
    have hpK : (K : Set V) ⊆ p n ⁻¹' (F : Set V) := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨w, hwp, -, htr⟩ := hComm n u
      have htrzero : D.trace w = 0 := by simpa [LinearMap.mem_ker.mp hu] using htr
      obtain ⟨w', hw', heq⟩ : p n u ∈ (X n).map D.domain.subtype := by
        rw [← hRange]
        exact ⟨u, rfl⟩
      have he : w' = w := Subtype.ext (heq.trans hwp.symm)
      exact ⟨w, ⟨he ▸ hw', LinearMap.mem_ker.mpr htrzero⟩, hwp⟩
    have hAll : ∀ x : V, p n x ∈ F := by
      intro x
      have hClosed : IsClosed (p n ⁻¹' (F : Set V)) :=
        (Submodule.closed_of_finiteDimensional F).preimage (p n).continuous
      exact (closure_minimal hpK hClosed) (D.denseZeroTrace x)
    obtain ⟨w, heq⟩ : (v : V) ∈ LinearMap.range (p n).toLinearMap := by
      rw [hRange]
      exact ⟨v, hv, rfl⟩
    obtain ⟨z, hz, hf⟩ := hAll w
    have : z = v := Subtype.ext (hf.trans heq)
    exact LinearMap.mem_ker.mp (this ▸ hz.2)
  obtain ⟨u, hu⟩ : ∃ u, D.trace u ≠ 0 := by
    by_contra! h
    exact D.nonzeroTrace (LinearMap.ext h)
  have hPos : 0 < ‖D.trace u‖ := norm_pos_iff.mpr hu
  obtain ⟨n, v, hv, hdist⟩ := (hApprox u _ hPos).exists
  rw [hVanishing _ _ hv, sub_zero] at hdist
  nlinarith [sq_nonneg ‖(u : V) - (v : V)‖, sq_nonneg ‖D.curl u - D.curl v‖]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00689.main) := by
  rintro ⟨V, B, _, _, _, _, D, hD⟩
  exact noProjections D hD
