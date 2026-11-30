import OMAStatements.S_mo_103121
import Mathlib

open scoped Topology Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_103121.main := by
  intro A _ _ ι b f x T hT L D C
  let R : A → A →L[ℝ] A := fun c ↦ (ContinuousLinearMap.mul ℝ A).flip c
  have applyR (c y : A) : R c y = y * c := rfl
  have hR : L ↔ T = R (T 1) := by
    constructor
    · intro h
      ext y
      simpa [applyR] using h y 1
    · intro h
      intro v w
      calc
        T (v * w) = (v * w) * T 1 := DFunLike.congr_fun h (v * w)
        _ = v * (w * T 1) := mul_assoc _ _ _
        _ = v * T w := congrArg (v * ·) (DFunLike.congr_fun h w).symm
  refine ⟨?_, hR.trans ?_⟩
  · constructor
    · intro h
      refine ⟨T 1, ?_⟩
      have h' : HasFDerivAt f (R (T 1)) x := (hR.mp h) ▸ hT
      simpa only [applyR] using hasFDerivAt_iff_isLittleO_nhds_zero.mp h'
    · rintro ⟨c, hc⟩
      have h' : HasFDerivAt f (R c) x :=
        hasFDerivAt_iff_isLittleO_nhds_zero.mpr hc
      have he := hT.unique h'
      intro v w
      simp only [he, applyR, mul_assoc]
  · constructor
    · intro h i j
      exact congrArg (fun a : A ↦ b.repr a j) (DFunLike.congr_fun h (b i))
    · intro h
      apply ContinuousLinearMap.coe_injective
      apply b.ext
      intro i
      exact b.ext_elem (h i)
