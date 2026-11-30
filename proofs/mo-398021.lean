import OMAStatements.S_mo_398021
import Mathlib

open MvPolynomial ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_398021.main := by
  classical
  intro n m g p S hS
  refine ⟨?_, ?_⟩
  · intro hn
    let : CompactSpace S := isCompact_iff_compactSpace.mp hS
    let f : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(S, ℝ) :=
      { toFun := fun q ↦ ⟨fun x ↦ eval x.val q, (MvPolynomial.continuous_eval q).comp continuous_subtype_val⟩
        map_one' := by ext x; simp
        map_mul' := by intro a b; ext x; simp
        map_zero' := by ext x; simp
        map_add' := by intro a b; ext x; simp
        commutes' := by intro r; ext x; simp }
    have hsep : f.range.SeparatesPoints := by
      intro x y hxy
      have he : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      exact ⟨f (X i), ⟨f (X i), ⟨X i, rfl⟩, rfl⟩, by simpa [f] using hi⟩
    let sign : S → ℝ := fun x ↦ eval x.val p / |eval x.val p|
    have hs : Continuous sign := by
      exact (f p).continuous.div (f p).continuous.abs (fun x ↦ abs_ne_zero.mpr (hn x.val x.prop))
    obtain ⟨u, hu⟩ := exists_mem_subalgebra_near_continuous_of_separatesPoints
      f.range hsep sign hs (1 / 2) (by norm_num)
    obtain ⟨q, hq⟩ := u.property
    refine ⟨q, fun x hx ↦ ?_⟩
    have h := hu ⟨x, hx⟩
    change ‖(u.val : C(S, ℝ)) ⟨x, hx⟩ - sign ⟨x, hx⟩‖ < _ at h
    rw [← hq] at h
    change ‖eval x q - eval x p / |eval x p|‖ < _ at h
    rw [Real.norm_eq_abs] at h
    rw [map_mul]
    rcases lt_or_gt_of_ne (hn x hx) with hp | hp
    · have he : eval x p / |eval x p| = -1 := by
        rw [abs_of_neg hp, div_neg, div_self hp.ne]
      rw [he] at h
      exact mul_pos_of_neg_of_neg hp (by linarith [(abs_lt.mp h).2])
    · rw [abs_of_pos hp, div_self hp.ne'] at h
      exact mul_pos hp (by linarith [(abs_lt.mp h).1])
  · rintro ⟨q, hq⟩ x hx hz
    simpa [hz] using hq x hx
