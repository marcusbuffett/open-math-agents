import OMAStatements.S_mo_292280

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_292280.main := by
  intro H _ _ _ M P hM hPM f g hg hf z hz
  let u := (-resolvent M z) f
  have hr : z ∈ resolventSet ℂ M :=
    spectrum.notMem_iff.mp fun h => hz.ne' (hM.im_eq_zero_of_mem_spectrum h)
  have hinv : (algebraMap ℂ (H →L[ℂ] H) z - M) * resolvent M z = 1 := by
    have hun : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - M) := hr
    have he := congrArg
      (fun a : H →L[ℂ] H => a * (↑(hun.unit⁻¹) : H →L[ℂ] H)) hun.unit_spec
    rw [spectrum.resolvent_eq hr]
    exact he.symm.trans (Units.mul_inv hun.unit)
  have hu : M u - z • u = f := by
    have hh := DFunLike.congr_fun hinv f
    simp [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, u] at hh ⊢
    simpa [sub_eq_add_neg, add_comm] using hh
  have hcomm (v : H) : P (M v) = M (P v) :=
    DFunLike.congr_fun hPM.eq v
  have hv : P f = M (P u) - z • P u := by
    rw [← hu, map_sub, map_smul, hcomm]
  have hne : P u ≠ 0 := fun h => hf (by simp [hv, h])
  have hreal (v : H) : (⟪M v, v⟫_ℂ).im = 0 := by
    have hs : ⟪M v, v⟫_ℂ = ⟪v, M v⟫_ℂ :=
      (isSelfAdjoint_iff_isSymmetric.mp hM) v v
    have hi := congrArg Complex.im ((inner_conj_symm v (M v)).trans hs.symm)
    simp only [Complex.conj_im] at hi
    linarith
  have hvalue : (⟪g, u⟫_ℂ).im = z.im * ‖P u‖ ^ 2 := by
    rw [hg, adjoint_inner_left, hv, inner_sub_left, inner_smul_left,
      Complex.sub_im, hreal, inner_self_eq_norm_sq_to_K, Complex.mul_im]
    simp [pow_two, Complex.mul_re, Complex.mul_im]
  refine ⟨?_, hvalue, ?_⟩
  · change M u - z • u = f
    exact hu
  · rw [hvalue]
    exact mul_pos hz (pow_pos (norm_pos_iff.mpr hne) _)
