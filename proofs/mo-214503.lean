import OMAStatements.S_mo_214503

open OMA.S_mo_214503
open scoped BigOperators

open CategoryTheory AlgebraicGeometry Set

theorem OMA.solution : type_of% @OMA.S_mo_214503.main := by
  intro X p j₀ j₁ _ _ hp hcover hdisjoint
  have horigin : origin ≫ lineProjection = 𝟙 base := by
    rw [origin, lineProjection, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext1
    apply RingHom.ext
    intro x
    exact Polynomial.eval_C
  have hgeneric : DenseRange generic := by
    change DenseRange (PrimeSpectrum.comap (Int.castRingHom ℚ))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (Int.cast_injective (α := ℚ))]
    exact bot_le
  let _ : IsDominant generic := ⟨hgeneric⟩
  refine ⟨origin ≫ j₀, ⟨by simp [hp, horigin], rfl⟩, ?_⟩
  rintro s ⟨hs, hg⟩
  have hr : range s ⊆ range j₀ := by
    rintro _ ⟨x, rfl⟩
    have hx : s x ∈ range j₀ ∪ range j₁ := hcover ▸ mem_univ _
    rcases hx with hx | hx
    · exact hx
    · have ho : IsOpen (s ⁻¹' range j₁) :=
        (IsOpenImmersion.isOpen_range j₁).preimage s.continuous
      obtain ⟨y, hy⟩ := hgeneric.exists_mem_open ho ⟨x, hx⟩
      have hy' : (generic ≫ s) y ∈ range j₁ := hy
      rw [hg] at hy'
      exact (Set.disjoint_left.mp hdisjoint (mem_range_self y) hy').elim
  let lift := IsOpenImmersion.lift j₀ s hr
  have hlift : lift ≫ j₀ = s := IsOpenImmersion.lift_fac _ _ _
  have hlg : generic ≫ lift = generic ≫ origin := by
    apply (cancel_mono j₀).mp
    simpa [Category.assoc, hlift] using hg
  have hlp : lift ≫ lineProjection = origin ≫ lineProjection := by
    calc
      lift ≫ lineProjection = s ≫ p := by rw [← hp, ← Category.assoc, hlift]
      _ = origin ≫ lineProjection := hs.trans horigin.symm
  have hsame : lift = origin :=
    ext_of_isDominant_of_isSeparated lineProjection hlp generic hlg
  rw [← hlift, hsame]
