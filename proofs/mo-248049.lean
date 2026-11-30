import OMAStatements.S_mo_248049
import Mathlib

open OMA.S_mo_248049

private theorem feasible_iff {m : ℕ} (z : Fin m → Bool) (w : Fin m → Fin m → Bool) :
    feasible z w ↔ ∀ i j, w i j = (z i && z j) := by
  constructor
  · intro h i j
    specialize h i j
    cases hi : z i <;> cases hj : z j <;> cases hw : w i j <;>
      (norm_num [binary, hi, hj, hw] at h <;> simp [hi, hj, hw])
  · intro h i j
    rw [h]
    cases z i <;> cases z j <;> norm_num [binary]

private theorem linear_eq_quadratic {m : ℕ} (a : Fin m → Fin m → ℝ)
    {z : Fin m → Bool} {w : Fin m → Fin m → Bool} (h : feasible z w) :
    linear a w = quadratic a z := by
  unfold linear quadratic
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(feasible_iff z w).mp h i j]
  cases z i <;> cases z j <;> simp [binary]

theorem OMA.solution : type_of% @OMA.S_mo_248049.main := by
  classical
  intro m a b _ _ h₀
  refine ⟨feasible_iff, ?_⟩
  let s := Finset.univ.filter (fun z : Fin m → Bool =>
    0 < quadratic a z ∧ 0 < quadratic b z)
  have hs (z : Fin m → Bool) :
      z ∈ s ↔ 0 < quadratic a z ∧ 0 < quadratic b z := by simp [s]
  obtain ⟨z₀, hz₀⟩ := h₀
  obtain ⟨zOpt, hzOpt, hmax⟩ := s.exists_max_image
    (fun z => quadratic a z / quadratic b z) ⟨z₀, (hs z₀).mpr hz₀⟩
  have hz := (hs zOpt).mp hzOpt
  let wOpt := fun i j => zOpt i && zOpt j
  have hwOpt : feasible zOpt wOpt := (feasible_iff _ _).mpr fun _ _ => rfl
  refine ⟨zOpt, hz, fun t => ⟨?_, ?_⟩⟩
  · constructor
    · intro ht
      refine ⟨zOpt, wOpt, hwOpt, ?_⟩
      rw [linear_eq_quadratic a hwOpt, linear_eq_quadratic b hwOpt]
      exact ⟨hz.1, hz.2, sub_pos.mpr ((lt_div_iff₀ hz.2).mp ht)⟩
    · rintro ⟨z, w, hw, ha, hb, ht⟩
      rw [linear_eq_quadratic a hw] at ha ht
      rw [linear_eq_quadratic b hw] at hb ht
      exact ((lt_div_iff₀ hb).mpr (sub_pos.mp ht)).trans_le
        (hmax z ((hs z).mpr ⟨ha, hb⟩))
  · constructor
    · intro ht
      constructor
      · refine ⟨zOpt, wOpt, hwOpt, ?_⟩
        rw [linear_eq_quadratic a hwOpt, linear_eq_quadratic b hwOpt]
        exact ⟨hz.1, hz.2, sub_eq_zero.mpr (((eq_div_iff hz.2.ne').mp ht).symm)⟩
      · intro z w hw ha hb
        rw [linear_eq_quadratic a hw] at ha ⊢
        rw [linear_eq_quadratic b hw] at hb ⊢
        rw [ht]
        exact sub_nonpos.mpr ((div_le_iff₀ hb).mp (hmax z ((hs z).mpr ⟨ha, hb⟩)))
    · rintro ⟨⟨z, w, hw, ha, hb, heq⟩, hle⟩
      rw [linear_eq_quadratic a hw] at ha heq
      rw [linear_eq_quadratic b hw] at hb heq
      have h₁ := hmax z ((hs z).mpr ⟨ha, hb⟩)
      have h₂ := hle zOpt wOpt hwOpt
        (by simpa only [linear_eq_quadratic a hwOpt] using hz.1)
        (by simpa only [linear_eq_quadratic b hwOpt] using hz.2)
      rw [linear_eq_quadratic a hwOpt, linear_eq_quadratic b hwOpt] at h₂
      exact le_antisymm
        (((eq_div_iff hb.ne').mpr (sub_eq_zero.mp heq).symm).le.trans h₁)
        ((div_le_iff₀ hz.2).mpr
          (sub_nonpos.mp h₂))
