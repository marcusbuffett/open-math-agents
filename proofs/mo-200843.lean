import OMAStatements.S_mo_200843

open OMA.S_mo_200843
open scoped BigOperators

open MvPowerSeries

private noncomputable def sumOfVariables (k : Type*) [Field k] : MvPowerSeries ℕ k :=
  by classical exact fun d => if d ∈ Set.range (fun i : ℕ => Finsupp.single i 1) then 1 else 0

private lemma spec_sumOfVariables {k : Type*} [Field k] (i : ℕ) :
    killCompl (⟨fun _ : Unit => i, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ ℕ)
      (sumOfVariables k) ≠ 0 := by
  intro h
  have hc := congrArg (coeff (Finsupp.single () 1)) h
  have hl : coeff (Finsupp.single i 1) (sumOfVariables k) = (1 : k) := by
    rw [coeff_apply, sumOfVariables, if_pos]
    exact Set.mem_range_self i
  have hz : coeff (Finsupp.single () 1) (0 : MvPowerSeries Unit k) = 0 :=
    (coeff (Finsupp.single () 1)).map_zero
  rw [coeff_killCompl, Finsupp.embDomain_single, hz] at hc
  exact one_ne_zero (hl.symm.trans hc)

theorem OMA.solution : type_of% @OMA.S_mo_200843.main := by
  classical
  intro k _
  dsimp only
  let A := MvPowerSeries ℕ k
  let I : Ideal A := variableIdeal k
  let M : Ideal A := RingHom.ker (constantCoeff : A →+* k)
  change ¬ IsArtinian (A ⧸ I) (M.map (Ideal.Quotient.mk I))
  have hI : I ≤ M := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact constantCoeff_X i
  have hmax : M = IsLocalRing.maximalIdeal A := by
    ext f
    change constantCoeff f = 0 ↔ ¬ IsUnit f
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_ne_iff]
  have hIproper : I ≠ ⊤ := ne_top_of_le_ne_top (hmax ▸ (IsLocalRing.maximalIdeal.isMaximal A).ne_top) hI
  let : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIproper
  let q := Ideal.Quotient.mk I
  let : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have hmap : M.map q = IsLocalRing.maximalIdeal (A ⧸ I) := by
    have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp [q, hmax, sup_eq_left.mpr (hmax ▸ hI)]
  intro h
  have hArt : IsArtinianRing (A ⧸ I) := by
    apply (isArtinian_iff_submodule_quotient (M.map q : Submodule (A ⧸ I) (A ⧸ I))).mpr
    refine ⟨h, ?_⟩
    rw [hmap]
    change IsArtinian (A ⧸ I) (IsLocalRing.ResidueField (A ⧸ I))
    exact isArtinian_of_surjective_algebraMap
      (R := IsLocalRing.ResidueField (A ⧸ I))
      (M := IsLocalRing.ResidueField (A ⧸ I))
      IsLocalRing.residue_surjective
  obtain ⟨n, hn⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient I
  have hzero : constantCoeff (sumOfVariables k) = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [sumOfVariables, coeff_apply]
  have hmem : sumOfVariables k ^ n ∈ I :=
    hn (Ideal.pow_mem_pow (hmax ▸ (show sumOfVariables k ∈ M from hzero)) n)
  obtain ⟨s, hs, hspan⟩ := Submodule.mem_span_finite_of_mem_span hmem
  have hs' : (s : Set A) ⊆ Set.range (X : ℕ → A) := hs
  have hX : Function.Injective (X : ℕ → A) := by
    intro i j he
    by_contra hn
    have hc := congrArg (coeff (Finsupp.single i 1)) he
    rw [coeff_X, coeff_X, if_pos rfl, if_neg] at hc
    · exact one_ne_zero hc
    · exact fun h => hn ((Finsupp.single_left_inj Nat.one_ne_zero).mp h)
  have hfinite : (X ⁻¹' (s : Set A) : Set ℕ).Finite :=
    s.finite_toSet.preimage hX.injOn
  obtain ⟨i, hi⟩ := hfinite.exists_notMem
  let e : Unit ↪ ℕ := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let f := killCompl (R := k) e
  have hle : Ideal.span (s : Set A) ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨j, rfl⟩ := hs' hx
    apply killCompl_X_eq_zero
    rintro ⟨_, rfl⟩
    exact hi hx
  have hp : f (sumOfVariables k) ^ n = 0 := by
    rw [← map_pow]
    exact hle hspan
  exact (pow_ne_zero n (spec_sumOfVariables i)) hp
