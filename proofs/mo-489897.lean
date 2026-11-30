import OMAStatements.S_mo_489897
import Mathlib

open OMA.S_mo_489897

private theorem graph_saturated {R : Type*} [CommRing R] [IsDomain R] (s : R) :
    Saturated (graph s) := by
  intro c hc v hv
  change v.2 = s * v.1
  change c * v.2 = s * (c * v.1) at hv
  rw [← mul_left_comm] at hv
  exact mul_left_cancel₀ hc hv

theorem OMA.solution : type_of% @OMA.S_mo_489897.main := by
  constructor
  · intro i
    dsimp only
    refine ⟨graph_saturated _, graph_saturated _, ?_⟩
    have hs : sectionCoeff i ≠ 0 := by
      unfold sectionCoeff
      split
      · exact one_ne_zero
      · exact MvPolynomial.X_ne_zero _
    apply le_antisymm _ bot_le
    rintro ⟨a, b⟩ hv
    obtain ⟨ha, hb⟩ := hv
    change b = 0 * a at ha
    change b = sectionCoeff i * a at hb
    simp only [zero_mul] at ha
    have ha0 := (mul_eq_zero.mp (hb.symm.trans ha)).resolve_left hs
    simp [ha, ha0]
  · let R := Chart 1
    let s : R := sectionCoeff 1
    have hX : s = MvPolynomial.X ⟨0, by decide⟩ := by
      simp [s, sectionCoeff]
    have hs : s ≠ 0 := hX ▸ MvPolynomial.X_ne_zero _
    intro h
    have hmem : s • ((0, 1) : R × R) ∈ graph (0 : R) ⊔ graph s := by
      apply Submodule.mem_sup.mpr
      exact ⟨(-1, 0), by change (0 : R) = 0 * (-1); simp,
        (1, s), by change s = s * 1; simp, by simp⟩
    obtain ⟨⟨a, b⟩, hab, ⟨c, d⟩, hcd, heq⟩ := Submodule.mem_sup.mp (h s hs _ hmem)
    change b = (0 : R) * a at hab
    change d = s * c at hcd
    have hd : b + d = 1 := congrArg Prod.snd heq
    simp only [zero_mul] at hab
    rw [hab, zero_add, hcd, hX] at hd
    have hcoeff := congrArg (MvPolynomial.constantCoeff : R →+* ℚ) hd
    simp at hcoeff
