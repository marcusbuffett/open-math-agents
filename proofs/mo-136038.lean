import OMAStatements.S_mo_136038

open AlgebraicGeometry CategoryTheory Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_136038.main) := by
  intro h
  let K := RatFunc (ZMod 2)
  let t : K := RatFunc.X
  let p : K[X] := Polynomial.X ^ 2 - C t
  have hi : Irreducible p := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · simp [p]
    · intro r hr
      have hr' : r ^ 2 = t := by
        apply sub_eq_zero.mp
        simpa [p, Polynomial.IsRoot] using hr
      have ht : t ≠ 0 := RatFunc.X_ne_zero
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr'; exact ht hr'.symm
      have hd := congrArg RatFunc.intDegree hr'
      rw [pow_two] at hd
      change RatFunc.intDegree (r * r) = RatFunc.intDegree (RatFunc.X : K) at hd
      rw [RatFunc.intDegree_mul hr0 hr0, RatFunc.intDegree_X] at hd
      omega
  let L := AdjoinRoot p
  let : Fact (Irreducible p) := ⟨hi⟩
  let : Field L := inferInstanceAs (Field (AdjoinRoot p))
  let b := AdjoinRoot.powerBasis hi.ne_zero
  let : Module.Finite K L := b.finite
  let : Module.Free K L := Module.Free.of_basis b.basis
  let hflat : Module.Flat K L := Module.Flat.of_free
  let : IsNoetherian (Spec (.of K)) := isNoetherian_Spec.mpr inferInstance
  let : IsNoetherian (Spec (.of L)) := isNoetherian_Spec.mpr inferInstance
  let φ : CommRingCat.of K ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap K L)
  let f := Spec.map φ
  let : IsFinite f := (IsFinite.SpecMap_iff φ).mpr (by
    simpa [φ, RingHom.finite_algebraMap])
  let : Flat f := Flat.SpecMap_iff.mpr (by simpa [φ, RingHom.flat_algebraMap_iff] using hflat)
  have hdeg (y : Spec (.of K)) : f.finrank y = 2 := by
    rw [show f = Spec.map (CommRingCat.ofHom (algebraMap K L)) from rfl,
      Scheme.Hom.finrank_SpecMap_algebraMap K L (show PrimeSpectrum K from y),
      Module.rankAtStalk_eq_finrank_of_free]
    change Module.finrank K (AdjoinRoot p) = 2
    rw [b.finrank]
    simp [b, p]
  obtain ⟨σ, hσ, -, hgen⟩ := h (Spec (.of L)) (Spec (.of K)) f hdeg
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective σ
  have hcomp : φ ≫ ψ = φ := Spec.map_injective (by simpa [f, Spec.map_comp] using hσ)
  let g : L →ₐ[K] L :=
    { ψ.hom with
      commutes' := fun x => congrArg (fun z : CommRingCat.of K ⟶ CommRingCat.of L => z x) hcomp }
  have he : g = AlgHom.id K L := by
    apply AdjoinRoot.algHom_ext
    change g (AdjoinRoot.root p) = AdjoinRoot.root p
    let a := AdjoinRoot.root p
    have ha : a ^ 2 = algebraMap K L t := by
      apply sub_eq_zero.mp
      simpa [a, p, ← AdjoinRoot.algebraMap_eq] using AdjoinRoot.eval₂_root p
    have htwo : (2 : L) = 0 := by
      have hbase : (2 : K) = 0 := by
        have he' := congrArg (algebraMap (ZMod 2) K) (show (2 : ZMod 2) = 0 by decide)
        simpa only [map_ofNat, map_zero] using he'
      have he' := congrArg (algebraMap K L) hbase
      simpa only [map_ofNat, map_zero] using he'
    have hg : g a ^ 2 = a ^ 2 := by
      rw [← map_pow, ha, AlgHom.commutes]
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (n := 2) (by decide)).mp
    calc
      (g a - a) ^ 2 = g a ^ 2 + a ^ 2 - 2 * (g a * a) := by ring
      _ = 0 := by rw [hg, htwo, zero_mul, sub_zero, ← two_mul, htwo, zero_mul]
  have heψ : ψ = 𝟙 (CommRingCat.of L) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact congrArg (fun z : L →ₐ[K] L => z x) he
  apply hgen
  rw [heψ, Spec.map_id, Category.comp_id]
