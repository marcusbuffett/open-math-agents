import OMAStatements.S_mo_289408

open NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_289408.main := by
  intro X _ _ _ Y _ n T hsep
  let U : (StrongDual ℝ (X ⧸ Y)) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f => T (f.comp Y.mkQL)
      map_add' := fun f g => by rw [ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun c f => by rw [ContinuousLinearMap.smul_comp, map_smul]; rfl }
  let N := U.ker
  let : NormedAddCommGroup (StrongDual ℝ (X ⧸ Y)) := inferInstance
  let : NormedSpace ℝ (StrongDual ℝ (X ⧸ Y)) := inferInstance
  let : NormedAddCommGroup ↥N := inferInstance
  let : NormedSpace ℝ ↥N := inferInstance
  let E : StrongDual ℝ (StrongDual ℝ (X ⧸ Y)) →ₗ[ℝ]
      Module.Dual ℝ (StrongDual ℝ (X ⧸ Y)) :=
    { toFun := ContinuousLinearMap.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P : Submodule ℝ (StrongDual ℝ (StrongDual ℝ (X ⧸ Y))) := N.dualAnnihilator.comap E
  have hE : Function.Injective E := fun f g h => by
    ext d
    exact LinearMap.congr_fun h d
  have : FiniteDimensional ℝ ((StrongDual ℝ (X ⧸ Y)) ⧸ N) := U.quotKerEquivRange.symm.finiteDimensional
  have : FiniteDimensional ℝ N.dualAnnihilator :=
    Submodule.finite_dualAnnihilator_iff.mpr inferInstance
  let EP : P →ₗ[ℝ] N.dualAnnihilator :=
    (E.comp P.subtype).codRestrict _ fun f => f.property
  have hEP : Function.Injective EP := by
    intro f g hh
    apply Subtype.ext
    apply hE
    exact congrArg (fun u : N.dualAnnihilator => u.val) hh
  let : AddCommGroup P := @Submodule.addCommGroup ℝ (StrongDual ℝ (StrongDual ℝ (X ⧸ Y))) inferInstance inferInstance inferInstance P
  have : FiniteDimensional ℝ P := FiniteDimensional.of_injective (V := ↥P) (V₂ := ↥N.dualAnnihilator) EP hEP
  have : IsClosed (P : Set (StrongDual ℝ (StrongDual ℝ (X ⧸ Y)))) := by
    exact Submodule.closed_of_finiteDimensional (𝕜 := ℝ) (E := (StrongDual ℝ (StrongDual ℝ (X ⧸ Y)))) P
  let J := inclusionInDoubleDual ℝ (X ⧸ Y)
  let R : StrongDual ℝ (StrongDual ℝ (X ⧸ Y)) →L[ℝ] StrongDual ℝ N :=
    (ContinuousLinearMap.compL ℝ N (StrongDual ℝ (X ⧸ Y)) ℝ).flip N.subtypeL
  let L := R.comp J
  have hker (G : StrongDual ℝ (StrongDual ℝ (X ⧸ Y))) : R G = 0 ↔ G ∈ P := by
    change R G = 0 ↔ E G ∈ N.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator, ContinuousLinearMap.ext_iff]
    exact ⟨fun h f hf => h ⟨f, hf⟩, fun h f => h f f.property⟩
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    apply hsep x
    intro f hf
    exact (Submodule.mem_dualAnnihilator (E (J x))).mp ((hker (J x)).mp hx) f hf
  have hsurj : Function.Surjective R := by
    intro g
    obtain ⟨G, hG, _⟩ := exists_extension_norm_eq N g
    exact ⟨G, ContinuousLinearMap.ext hG⟩
  have hJ : IsClosed (LinearMap.range J.toLinearMap :
      Set (StrongDual ℝ (StrongDual ℝ (X ⧸ Y)))) :=
    (inclusionInDoubleDualLi (E := X ⧸ Y) ℝ).isometry.isClosedEmbedding.isClosed_range
  have hR : IsClosed (Set.range L) := by
    apply (R.isQuotientMap hsurj).isClosed_preimage.mp
    have hpre : R ⁻¹' (Set.range L) =
        ((LinearMap.range J.toLinearMap ⊔ P : Submodule ℝ
          (StrongDual ℝ (StrongDual ℝ (X ⧸ Y)))) : Set _) := by
      ext G
      constructor
      · rintro ⟨x, hx⟩
        have hdiff : G - J x ∈ P := by
          apply (hker _).mp
          rw [map_sub, show R (J x) = R G from hx, sub_self]
        have hs := Submodule.add_mem_sup (S := LinearMap.range J.toLinearMap)
          (T := P) (LinearMap.mem_range_self J.toLinearMap x) hdiff
        have hs' : J x + (G - J x) = G := by abel
        change J x + (G - J x) ∈ _ at hs
        rwa [hs'] at hs
      · intro hG
        obtain ⟨_, ⟨x, rfl⟩, G', hG', rfl⟩ := Submodule.mem_sup.mp hG
        refine ⟨x, ?_⟩
        change R (J x) = R (J x + G')
        rw [map_add, (hker _).mpr hG', add_zero]
    rw [hpre]
    exact Submodule.isClosed_sup_finiteDimensional _ _ hJ
  obtain ⟨k, hk⟩ := L.antilipschitz_of_injective_of_isClosed_range hinj hR
  refine ⟨2 * (k : ℝ) + 1, by positivity, ?_⟩
  intro x
  let g := L x
  have hbound : ‖x‖ ≤ (k : ℝ) * ‖g‖ := by
    simpa [dist_eq_norm, g] using hk.le_mul_dist x 0
  by_cases hg0 : ‖g‖ = 0
  · refine ⟨0, by simp, by simp, ?_⟩
    simpa [hg0] using hbound
  have hex : ∃ f : N, ‖f‖ = 1 ∧ ‖g‖ / 2 < ‖g f‖ := by
    by_contra! hn
    have hc := ContinuousLinearMap.opNorm_le_of_unit_norm (f := g)
      (show 0 ≤ ‖g‖ / 2 by positivity) hn
    exact hg0 (by linarith [norm_nonneg g])
  obtain ⟨f, hf, hfg⟩ := hex
  have hval : ‖g f‖ = ‖(f : (StrongDual ℝ (X ⧸ Y))) x‖ := rfl
  refine ⟨f, f.property, hf.le, ?_⟩
  rw [← hval]
  calc
    ‖x‖ ≤ (k : ℝ) * ‖g‖ := hbound
    _ ≤ (k : ℝ) * (2 * ‖g f‖) :=
      mul_le_mul_of_nonneg_left (by linarith) k.coe_nonneg
    _ ≤ (2 * (k : ℝ) + 1) * ‖g f‖ := by nlinarith [norm_nonneg (g f)]
