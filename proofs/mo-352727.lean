import OMAStatements.S_mo_352727
import Mathlib

open OMA.S_mo_352727

open Set Module
open scoped Matrix InnerProductSpace

private def swapChart {n k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n) :
    Fin l ⊕ Fin k ≃ Fin n := (Equiv.sumComm _ _).trans e

private theorem perp_graph {n k l : ℕ} (h : k + l = n)
    (e : Fin k ⊕ Fin l ≃ Fin n) (A : Matrix (Fin l) (Fin k) ℂ) :
    perp h (graphChart e A) = graphChart (swapChart e) (-Aᴴ) := by
  apply Subtype.ext
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro v hv
    rcases hv with ⟨y, rfl⟩
    change (graphMap (swapChart e) (-Aᴴ)) y ∈ (graphChart e A).1ᗮ
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases hu with ⟨x, rfl⟩
    rw [PiLp.inner_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      Function.comp_apply, Equiv.symm_apply_apply, RCLike.inner_apply]
    have he (i : Fin k ⊕ Fin l) : (swapChart e).symm (e i) = Equiv.sumComm _ _ i := by
      simp [swapChart]
    have hl (i : Fin k) : (swapChart e).symm (e (Sum.inl i)) = Sum.inr i := he _
    have hr (j : Fin l) : (swapChart e).symm (e (Sum.inr j)) = Sum.inl j := he _
    simp only [hl, hr, Sum.elim_inl, Sum.elim_inr, Matrix.neg_mulVec, Pi.neg_apply,
      Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul,
      Finset.mul_sum]
    have hswap :
        (∑ i : Fin k, (-(∑ j : Fin l, star (A j i) * y j)) * star (x i)) =
        -(∑ j : Fin l, ∑ i : Fin k, y j * (star (A j i) * star (x i))) := by
      simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      congr 1
      refine Eq.trans ?_ Finset.sum_comm
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    change ((∑ i : Fin k, (-(∑ j : Fin l, star (A j i) * y j)) * star (x i)) +
      ∑ j : Fin l, ∑ i : Fin k, y j * (star (A j i) * star (x i))) = 0
    rw [hswap, neg_add_cancel]
  · exact le_of_eq ((perp h (graphChart e A)).2.trans (graphChart (swapChart e) (-Aᴴ)).2.symm)

private theorem invert_perp {n k l : ℕ} (h : k + l = n) (V : Grass n k) :
    perp (show l + k = n by omega) (perp h V) = V :=
  Subtype.ext V.1.orthogonal_orthogonal

private noncomputable def changeEquations {k l : ℕ} :
    MvPolynomial (Fin k × Fin l) ℂ →+* MvPolynomial (Fin l × Fin k) ℂ :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (starRingEnd ℂ))
    (fun ij => -MvPolynomial.X (ij.2, ij.1))

private theorem eval_changeEquations {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℂ)
    (p : MvPolynomial (Fin k × Fin l) ℂ) :
    MvPolynomial.eval (fun ij => A ij.1 ij.2) (changeEquations p) =
      star (MvPolynomial.eval (fun ij => (-Aᴴ) ij.1 ij.2) p) := by
  have he :
      (MvPolynomial.eval (fun ij => A ij.1 ij.2)).comp changeEquations =
        (starRingEnd ℂ).comp (MvPolynomial.eval (fun ij => (-Aᴴ) ij.1 ij.2)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [changeEquations]
    · intro ij
      simp [changeEquations, Matrix.conjTranspose_apply]
  exact RingHom.congr_fun he p

private theorem chartClosed_preimage {n k l : ℕ} (h : k + l = n) {Z : Set (Grass n l)}
    (hZ : chartClosed (l := k) Z) : chartClosed (l := l) (perp h ⁻¹' Z) := by
  intro e
  obtain ⟨P, hP⟩ := hZ (swapChart e)
  refine ⟨changeEquations '' P, fun A => ?_⟩
  rw [mem_preimage, perp_graph, hP]
  constructor
  · rintro h _ ⟨p, hp, rfl⟩
    rw [eval_changeEquations, h p hp, star_zero]
  · intro h p hp
    have hh := h (changeEquations p) ⟨p, hp, rfl⟩
    simpa [eval_changeEquations] using congrArg star hh

theorem OMA.solution : type_of% @OMA.S_mo_352727.main := by
  intro n k l h U hU
  have h' : l + k = n := by omega
  have he : perp h '' U = perp h' ⁻¹' U := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa only [mem_preimage, invert_perp] using hu
    · intro hv
      exact ⟨perp h' v, hv, invert_perp h' v⟩
  constructor
  · rw [he]
    exact chartClosed_preimage h' hU.1
  · intro Z hZ hUZ
    have hAll : perp h ⁻¹' Z = univ :=
      hU.2 _ (chartClosed_preimage h hZ) (fun u hu => hUZ ⟨u, hu, rfl⟩)
    apply eq_univ_of_forall
    intro v
    have hm : perp h' v ∈ perp h ⁻¹' Z := by rw [hAll]; trivial
    simpa only [mem_preimage, invert_perp] using hm
