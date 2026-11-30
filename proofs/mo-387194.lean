import OMAStatements.S_mo_387194

open OMA.S_mo_387194
open scoped BigOperators

open scoped Manifold

theorem OMA.solution : type_of% @OMA.S_mo_387194.main := by
  intro E _ _ H _ I G _ _ _ _ F _ _ K _ J M _ _ A _ _ ρ hρ s z hs v
  let g : M → G := fun w => (s w)⁻¹
  let l : G → G := fun b => s z * b
  let L : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A (ρ (s z))
  have hL (a : A) : mfderiv (𝓘(ℂ, A)) (𝓘(ℂ, A)) L a = L := by
    rw [mfderiv_eq_fderiv]
    exact L.hasFDerivAt.fderiv
  have hl : MDifferentiableAt I I l (g z) :=
    (contMDiffAt_mul_left (I := I) (n := 1)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt J (𝓘(ℂ, A)) (ρ ∘ g) z := (hρ (g z)).comp z hs
  have hcomp : L ∘ (ρ ∘ g) = ρ ∘ (l ∘ g) := by
    funext w
    exact (map_mul ρ (s z) (g w)).symm
  have hd := mfderiv_comp z L.differentiableAt.mdifferentiableAt hg
  rw [hcomp, mfderiv_comp z (hρ ((l ∘ g) z)) (hl.comp z hs), hL] at hd
  have he : (l ∘ g) z = 1 := mul_inv_cancel _
  rw [he] at hd
  exact (congrArg (fun D : TangentSpace J z →L[ℂ] A => D v) hd).symm
