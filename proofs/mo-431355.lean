import OMAStatements.S_mo_431355
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_431355.main := by
  classical
  intro nodes ω hω f hf target
  let z := Complex.I * (ω : ℂ)
  let p (u : ℂ) := ∏ a ∈ nodes, (u - (a : ℂ))
  have hp : p z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a _
    apply sub_ne_zero.mpr
    intro h
    exact hω (by simpa [z, Complex.mul_im] using congrArg Complex.im h)
  let c := (target - f z) / p z
  refine ⟨fun u => f u + c * p u, hf.add ((differentiable_const c).mul ?_), ?_, ?_⟩
  · unfold p
    exact Differentiable.fun_finsetProd fun a _ => differentiable_id.sub (differentiable_const (a : ℂ))
  · intro a ha
    have h : p (a : ℂ) = 0 := Finset.prod_eq_zero ha (sub_self _)
    simp [h]
  · change f z + c * p z = target
    dsimp [c]
    rw [div_mul_cancel₀ _ hp]
    ring
