import OMAStatements.S_mo_378386

open OMA.S_mo_378386
open scoped BigOperators

open scoped ContDiff

private theorem smooth_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : smoothFunctions E) : ContDiff ℝ ∞ (fderiv ℝ f.val) :=
  (show ContDiff ℝ ∞ f.val from f.property).fderiv_right (by simp)

private noncomputable def directional {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗ[ℝ] Module.End ℝ (smoothFunctions E) where
  toFun v :=
    { toFun := fun f => ⟨fun x => fderiv ℝ f.val x v, (smooth_fderiv f).clm_apply contDiff_const⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        funext x
        change fderiv ℝ (f.val + g.val) x v =
          fderiv ℝ f.val x v + fderiv ℝ g.val x v
        rw [fderiv_add ((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp) x)
          ((show ContDiff ℝ ∞ g.val from g.property).differentiable (by simp) x)]
        rfl
      map_smul' := by
        intro c f
        apply Subtype.ext
        funext x
        change fderiv ℝ (c • f.val) x v = c * fderiv ℝ f.val x v
        rw [fderiv_const_smul_field]
        rfl }
  map_add' v w := by
    ext f x
    exact (fderiv ℝ f.val x).map_add v w
  map_smul' c v := by
    ext f x
    exact (fderiv ℝ f.val x).map_smul c v

private theorem directional_commute {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : E) : directional v * directional w = directional w * directional v := by
  ext f x
  change fderiv ℝ (fun y => fderiv ℝ f.val y w) x v =
    fderiv ℝ (fun y => fderiv ℝ f.val y v) x w
  have hf (y : E) := ((show ContDiff ℝ ∞ f.val from f.property).differentiable (by simp) y).hasFDerivAt
  have hg := ((smooth_fderiv f).differentiable (by simp) x).hasFDerivAt
  have he (a b : E) :
      fderiv ℝ (fun y => fderiv ℝ f.val y a) x b =
        fderiv ℝ (fderiv ℝ f.val) x b a := by
    rw [(hg.clm_apply (hasFDerivAt_const a x)).fderiv]
    simp
  rw [he, he]
  exact second_derivative_symmetric hf hg v w

theorem OMA.solution : type_of% @OMA.S_mo_378386.main := by
  intro E _ _ F sectionMap _
  let directions := directional.comp sectionMap
  let T := TensorAlgebra.lift ℝ directions
  have hk : TensorAlgebra.symRingCon ℝ (E ⧸ F) ≤ RingCon.ker T.toRingHom := by
    apply RingCon.ringConGen_le.2
    intro a b hab
    cases hab with
    | mul_comm v w =>
      simp only [RingCon.ker_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
      change (TensorAlgebra.lift ℝ directions) (TensorAlgebra.ι ℝ v) *
          (TensorAlgebra.lift ℝ directions) (TensorAlgebra.ι ℝ w) = _
      simpa [T, directions, TensorAlgebra.lift_ι_apply] using
        directional_commute (sectionMap v) (sectionMap w)
  let D := RingCon.liftₐ _ T hk
  have hD (v : E ⧸ F) : D (SymmetricAlgebra.ι ℝ (E ⧸ F) v) = directions v := by
    exact (RingCon.liftₐ_mk _ T hk (TensorAlgebra.ι ℝ v)).trans
      (TensorAlgebra.lift_ι_apply _ _)
  refine ⟨D, ?_, ?_⟩
  · intro v f x
    rw [hD]
    rfl
  · intro G hG
    apply AlgHom.ext
    intro p
    induction p using SymmetricAlgebra.induction with
    | algebraMap r => rw [G.commutes, D.commutes]
    | ι v =>
      ext f x
      change ((G (SymmetricAlgebra.ι ℝ (E ⧸ F) v)) f).val x =
        ((D (SymmetricAlgebra.ι ℝ (E ⧸ F) v)) f).val x
      rw [hG, hD]
      rfl
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
