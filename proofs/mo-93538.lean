import OMAStatements.S_mo_93538

open OMA.S_mo_93538 IsCyclotomicExtension
open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_93538.main) := by
  classical
  intro H
  let K := CyclotomicField 8 ℚ
  have : NeZero (8 : ℕ) := ⟨by decide⟩
  have : NeZero ((8 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {8} ℚ K :=
    CyclotomicField.isCyclotomicExtension (n := 8) (K := ℚ)
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {8} ℚ K
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {8} ℚ K
  let ζ : K := zeta 8 ℚ K
  have hz : IsPrimitiveRoot ζ 8 := zeta_spec 8 ℚ K
  let g := autEquivPow K (Polynomial.cyclotomic.irreducible_rat (n := 8) (by decide))
  let u : (ZMod 8)ˣ := ZMod.unitOfCoprime 7 (by decide)
  let v : (ZMod 8)ˣ := ZMod.unitOfCoprime 3 (by decide)
  let τ := g.symm u
  let σ := g.symm v
  have action (w : (ZMod 8)ˣ) : g.symm w ζ = ζ ^ (w : ZMod 8).val := by
    have h := hz.autToPow_spec ℚ (g.symm w)
    change ζ ^ ((g (g.symm w) : (ZMod 8)ˣ) : ZMod 8).val = _ at h
    rw [g.apply_symm_apply] at h
    exact h.symm
  have ht : τ ζ = ζ ^ 7 := action u
  have hs : σ ζ = ζ ^ 3 := action v
  have ht' : τ ζ ≠ ζ := by
    intro h
    rw [ht] at h
    exact (by decide : (7 : ℕ) ≠ 1)
      (hz.pow_inj (by decide) (by decide) (h.trans (pow_one ζ).symm))
  have ht2 : τ ^ 2 = 1 := by
    apply g.injective
    rw [map_pow, map_one, g.apply_symm_apply]
    decide
  have htorder : orderOf τ = 2 :=
    orderOf_eq_prime ht2 (fun h => ht' (by simp [h]))
  let d : ZMod 8 → K := fun i => ζ ^ i.val
  have hd1 : d 1 = ζ := by change ζ ^ 1 = ζ; exact pow_one ζ
  have hd (i : ZMod 8) : d i ^ 8 = 1 := by
    dsimp [d]
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have unit_of_pow (x : K) (hx : x ^ 8 = 1) : integralUnit x := by
    have hx' : x ≠ 0 := by rintro rfl; simp at hx
    refine ⟨hx', IsIntegral.of_pow (n := 8) (by decide) (by rw [hx]; exact isIntegral_one), ?_⟩
    apply IsIntegral.of_pow (n := 8) (by decide)
    rw [inv_pow, hx, inv_one]
    exact isIntegral_one
  have hgen : Algebra.adjoin ℚ (Set.range d) = ⊤ := by
    apply top_unique
    have hbase := (hz.powerBasis ℚ).adjoin_gen_eq_top
    rw [IsPrimitiveRoot.powerBasis_gen ℚ hz] at hbase
    rw [← hbase]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ⟨1, hd1⟩)
  let ρ : (K ≃ₐ[ℚ] K) →* Equiv.Perm (ZMod 8) :=
    (MulAction.toPermHom (ZMod 8)ˣ (ZMod 8)).comp g.toMonoidHom
  have hρ : Function.Injective ρ := by
    intro x y h
    apply g.injective
    apply Units.ext
    have ht := congrArg (fun p : Equiv.Perm (ZMod 8) => p 1) h
    simpa [ρ, MulAction.toPermHom_apply, Units.smul_def, smul_eq_mul] using ht
  have hperm : ∃ p : Equiv.Perm (ZMod 8), ∀ i, d 1 * τ (d i) = d (p i) ∨
      d 1 * τ (d i) = -d (p i) := by
    let p : Equiv.Perm (ZMod 8) :=
      ⟨fun i => 1 - i, fun i => 1 - i, fun i => by ring, fun i => by ring⟩
    refine ⟨p, fun i => Or.inl ?_⟩
    rw [hd1]
    change ζ * τ (ζ ^ i.val) = ζ ^ (1 - i).val
    rw [map_pow, ht, ← pow_mul, ← pow_succ']
    have hmod : 7 * i.val + 1 ≡ (1 - i).val [MOD 8] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ 8).mp
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id]
      rw [show (7 : ZMod 8) = -1 by decide]
      ring
    rw [(hz.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq, ← hz.eq_orderOf]
    exact hmod
  obtain ⟨m, hm⟩ := H K (ZMod 8) d 1 τ hgen
    (fun x y => g.injective (by simp only [map_mul]; exact mul_comm _ _))
    ⟨ρ, hρ⟩
    (fun i => (unit_of_pow _ (hd i)).2.1)
    (fun i x => unit_of_pow _ (by rw [div_pow, ← map_pow, hd i, map_one, div_one]))
    (unit_of_pow _ (hd 1)) (by simpa only [hd1] using ht')
    (Or.inl (by
      rw [htorder, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
      norm_num only [Nat.zero_add, zero_add, pow_one, one_mul, ht2, hd1]
      change τ ζ * ζ = 1
      rw [ht, ← pow_succ, hz.pow_eq_one]))
    hperm σ
  rw [hd1, hs, ← zpow_mod_orderOf, htorder] at hm
  change ζ ^ 3 = (τ ^ (m % (2 : ℤ))) ζ at hm
  have hm' : m % (2 : ℤ) = 0 ∨ m % (2 : ℤ) = 1 := by omega
  rcases hm' with h | h
  · rw [h, zpow_zero] at hm
    change ζ ^ 3 = ζ at hm
    exact (by decide : (3 : ℕ) ≠ 1) (hz.pow_inj (by decide) (by decide) (hm.trans (pow_one ζ).symm))
  · rw [h, zpow_one, ht] at hm
    exact (by decide : (3 : ℕ) ≠ 7) (hz.pow_inj (by decide) (by decide) hm)
