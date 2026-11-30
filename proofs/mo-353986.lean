import OMAStatements.S_mo_353986
import Mathlib

open OMA.S_mo_353986

private noncomputable def swapCoordinates (x : H) : H := by
  refine ⟨fun i : ℕ × ℕ => x i.swap, ?_⟩
  apply memℓp_gen
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hs : Summable (fun i : ℕ × ℕ => ‖x i‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff hp).mp (lp.memℓp x)
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs

theorem OMA.solution : type_of% @OMA.S_mo_353986.main := by
  constructor
  · have hinv : ∀ x, swapCoordinates (swapCoordinates x) = x := by
      intro x
      ext i
      exact congrArg x (Prod.swap_swap i)
    let e : H ≃ₗ[ℂ] H :=
      { toFun := swapCoordinates
        invFun := swapCoordinates
        left_inv := hinv
        right_inv := hinv
        map_add' := by intro x y; ext i; rfl
        map_smul' := by intro c x; ext i; rfl }
    refine ⟨⟨e, ?_⟩, fun x i j => rfl⟩
    intro x
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    simp only [lp.norm_eq_tsum_rpow hp]
    congr 1
    exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun i : ℕ × ℕ => ‖x i‖ ^ (2 : ENNReal).toReal)
  · intro g hg
    rintro ⟨h, he⟩
    have hcomp := hg.comp_clm h
    change IsCompactOperator (g.comp h) at hcomp
    rw [he] at hcomp
    have hd : FiniteDimensional ℂ H :=
      FiniteDimensional.of_isCompactOperator_id hcomp
    let B : HilbertBasis (ℕ × ℕ) ℂ H := default
    have hf : Finite (ℕ × ℕ) :=
      Cardinal.mk_lt_aleph0_iff.mp B.orthonormal.linearIndependent.lt_aleph0_of_finiteDimensional
    exact (not_finite_iff_infinite.mpr (inferInstance : Infinite (ℕ × ℕ))) hf
