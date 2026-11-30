import OMAStatements.S_mo_62724
import Mathlib

open Polynomial MulAction OMA.S_mo_62724 IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_62724.main := by
  classical
  intro L _ H hH
  dsimp only
  let K := FixedPoints.subfield H L
  let : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  change IsCompact (Set.range fun g : H => (g.val : L → L)) at hH
  have orbitFinite (x : L) : (orbit H x).Finite := by
    have hc := hH.image (continuous_apply x)
    convert hc.finite_of_discrete using 1
    ext y
    simp [orbit]
  have splitPoly (x : L) :
      ∃ p : K[X], p.Monic ∧ aeval x p = 0 ∧
        (p.map (algebraMap K L)).Splits ∧ (p.map (algebraMap K L)).Separable := by
    have : Finite (orbit H x) := (orbitFinite x).to_subtype
    have : Finite (H ⧸ stabilizer H x) := Finite.of_equiv _ (orbitEquivQuotientStabilizer H x)
    let := Fintype.ofFinite (H ⧸ stabilizer H x)
    let q : L[X] := ∏ g : H ⧸ stabilizer H x, (X - C (ofQuotientStabilizer H x g))
    have hq (g : H) : g • q = q := by
      unfold q
      exact Finset.smul_prod'.trans <|
        Fintype.prod_bijective _ (MulAction.bijective g) _ _ fun z => by
          rw [ofQuotientStabilizer_smul, smul_sub, Polynomial.smul_X, Polynomial.smul_C]
    let p := q.toSubring K.toSubring fun c hc g => by
      obtain ⟨n, _, hn⟩ := Polynomial.mem_coeffs_iff.mp hc
      rw [hn, ← Polynomial.coeff_smul, hq]
    have hp : p.map (algebraMap K L) = q := Polynomial.map_toSubring ..
    refine ⟨p, (Polynomial.monic_toSubring ..).mpr ?_, ?_, ?_, ?_⟩
    · exact Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    · rw [aeval_def, eval₂_eq_eval_map, hp]
      unfold q
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk 1)) (by simp)
    · rw [hp]
      exact Splits.prod fun _ _ => Splits.X_sub_C _
    · rw [hp]
      exact separable_prod_X_sub_C_iff.mpr (injective_ofQuotientStabilizer H x)
  have minpolyFacts (x : L) :
      IsIntegral K x ∧ ((minpoly K x).map (algebraMap K L)).Splits ∧
        (minpoly K x).Separable := by
    obtain ⟨p, hm, hx, hs, hsep⟩ := splitPoly x
    have hi : IsIntegral K x := ⟨p, hm, hx⟩
    have hd := minpoly.dvd K x hx
    refine ⟨hi, hs.of_dvd ((hm.map (algebraMap K L)).ne_zero) ?_, ?_⟩
    · exact map_dvd (Polynomial.mapRingHom (algebraMap K L)) hd
    · exact ((Polynomial.separable_map (algebraMap K L)).mp hsep).of_dvd hd
  have hg : IsGalois K L := isGalois_iff.mpr
    ⟨⟨fun x => (minpolyFacts x).2.2⟩,
      normal_iff.mpr (fun x => ⟨(minpolyFacts x).1, (minpolyFacts x).2.1⟩)⟩
  refine ⟨hg, ?_, ⟨InfiniteGalois.IntermediateFieldEquivClosedSubgroup⟩⟩
  have : ContinuousSMul (L ≃ₐ[K] L) L :=
    continuousSMul_iff_stabilizer_isOpen.mpr stabilizer_isOpen_of_isIntegral
  let S : Subgroup (L ≃ₐ[K] L) := H.comap { toFun := AlgEquiv.toRingEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hc : IsClosed (S : Set (L ≃ₐ[K] L)) := by
    have hp : Continuous (fun g : L ≃ₐ[K] L => (g : L → L)) :=
      continuous_pi fun x => continuous_id.smul (continuous_const (y := x))
    convert hH.isClosed.preimage hp using 1
    ext g
    constructor
    · intro h
      exact ⟨⟨g.toRingEquiv, h⟩, rfl⟩
    · rintro ⟨a, ha⟩
      have he : a.val = g.toRingEquiv := RingEquiv.ext (congrFun ha)
      change g.toRingEquiv ∈ H
      exact he ▸ a.property
  have hf : fixedField S = ⊥ := by
    ext x
    rw [mem_fixedField_iff, mem_bot]
    constructor
    · intro hx
      refine ⟨⟨x, fun a => ?_⟩, rfl⟩
      exact hx (MulSemiringAction.toAlgEquiv K L a) a.property
    · rintro ⟨z, rfl⟩ g _
      exact g.commutes z
  have he := InfiniteGalois.fixingSubgroup_fixedField ⟨S, hc⟩
  change (fixedField S).fixingSubgroup = S at he
  rw [hf, fixingSubgroup_bot] at he
  intro g
  change g ∈ S
  rw [← he]
  exact Subgroup.mem_top _
