import OMAStatements.S_mo_383464

open OMA.S_mo_383464
open scoped BigOperators

open Polynomial UniformSpace

set_option maxHeartbeats 1000000 in
private theorem dense_algebraic {K L A B : Type*} [Field K] [NormedField L] [Field A]
    [NormedField B] [Algebra K L] [Algebra K A] [Algebra K B] [Algebra L B] [Algebra A B]
    [IsScalarTower K L B] [IsScalarTower K A B] [IsAlgClosed A] [IsAlgClosure L B]
    (hKL : DenseRange (algebraMap K L)) (hLB : Isometry (algebraMap L B)) :
    DenseRange (algebraMap A B) := by
  let : NormedAlgebra L B :=
    { toAlgebra := ‹Algebra L B›
      norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul, ← dist_zero_right, ← map_zero (algebraMap L B), hLB.dist_eq,
          dist_zero_right] }
  apply Metric.denseRange_iff.2
  intro b δ hδ
  let f := minpoly L b
  have hi : IsIntegral L b := Algebra.IsIntegral.isIntegral b
  have hfm : f.Monic := minpoly.monic hi
  have hdegree : f.natDegree ≠ 0 := (minpoly.natDegree_pos hi).ne'
  have hroot : f.aeval b = 0 := minpoly.aeval L b
  let ε := (δ / max ‖b‖ 1) ^ f.natDegree / (f.natDegree + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨g, hgm, hdeg, hgcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hKL hfm hε
  have hgsplit :
      ((g.map (algebraMap K L)).map (algebraMap L B)).Splits := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K L B,
      IsScalarTower.algebraMap_eq K A B, ← Polynomial.map_map]
    exact (IsAlgClosed.splits _).map _
  obtain ⟨c, hc, hdist⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε hroot hfm
    (hgm.map (algebraMap K L))
    (by rw [Polynomial.natDegree_map]; exact hdeg.symm) hgcoeff hgsplit
  rw [Polynomial.aroots_def, Polynomial.map_map, ← IsScalarTower.algebraMap_eq K L B,
    IsScalarTower.algebraMap_eq K A B, ← Polynomial.map_map,
    (IsAlgClosed.splits (g.map (algebraMap K A))).roots_map, Multiset.mem_map] at hc
  obtain ⟨a, _, ha⟩ := hc
  refine ⟨a, ?_⟩
  have hmax : 0 < max ‖b‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd' := hdist
  have hscale : ((f.natDegree : ℝ) + 1) * ε = (δ / max ‖b‖ 1) ^ f.natDegree := by
    dsimp [ε]
    field_simp
  rw [hscale,
    ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hδ hmax).le,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hdegree), Real.rpow_one,
    div_mul_cancel₀ _ hmax.ne'] at hd'
  rw [dist_eq_norm, ha]
  exact hd'

theorem OMA.solution : type_of% @OMA.S_mo_383464.main := by
  constructor
  · intro K L B _ _ _ _ _ _ _ _ _ _ hKL hLB
    have h₀ : DenseRange (algebraMap K B) := dense_algebraic (A := K) hKL hLB
    have h₁ : DenseRange (algebraMap L B) := by
      apply h₀.mono
      rintro _ ⟨a, rfl⟩
      exact ⟨algebraMap K L a, (IsScalarTower.algebraMap_apply K L B a).symm⟩
    have hsurj : Function.Surjective (algebraMap L B) := by
      intro b
      have hab := h₁ b
      rwa [hLB.isClosedEmbedding.isClosed_range.closure_eq] at hab
    let : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    exact ⟨fun p => Splits.of_splits_map (algebraMap L B)
      (IsAlgClosed.splits (p.map (algebraMap L B))) (fun a _ => hsurj a)⟩
  · intro K L A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hKL _ hLB hAB
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    have hDense : DenseRange (algebraMap A B) := dense_algebraic hKL hLB
    refine ⟨hDense, ?_⟩
    let F := hAB.mapRingHom
    have hF : Isometry F := hAB.isometry_mapRingHom
    have heq (a : A) : F (a : Completion A) = (algebraMap A B a : Completion B) :=
      UniformSpace.Completion.map_coe hAB.uniformContinuous a
    have hr : DenseRange F := by
      have hh := (UniformSpace.Completion.denseRange_coe (α := B)).comp hDense
        (UniformSpace.Completion.continuous_coe B)
      apply hh.mono
      rintro _ ⟨a, rfl⟩
      exact ⟨(a : Completion A), heq a⟩
    have hsurj : Function.Surjective F := by
      intro b
      have hclosed : IsClosed (Set.range F) := hF.isClosedEmbedding.isClosed_range
      have hb := hr b
      rwa [hclosed.closure_eq] at hb
    let e := RingEquiv.ofBijective F ⟨hF.injective, hsurj⟩
    exact ⟨e, hF, heq⟩
