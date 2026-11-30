import OMAStatements.S_mo_450807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450807.main := by
  have rational (f : ℝ →ₗ[ℚ] ℝ) (q : ℚ) : f (q : ℝ) = (q : ℝ) * f 1 := by
    simpa [Rat.smul_def] using f.map_smul q (1 : ℝ)
  constructor
  · intro f hf x
    have hnonneg : 0 ≤ f 1 := by simpa using hf (show (0 : ℝ) ≤ 1 by norm_num)
    rcases hnonneg.eq_or_lt with hf0 | hfpos
    · obtain ⟨q, hq⟩ := exists_rat_gt x
      obtain ⟨r, hr⟩ := exists_rat_lt x
      have h₁ := hf hq.le
      have h₂ := hf hr.le
      rw [rational, ← hf0, mul_zero] at h₁ h₂
      simp [← hf0, le_antisymm h₁ h₂]
    · apply le_antisymm
      · by_contra! h
        obtain ⟨q, hxq, hq⟩ := exists_rat_btwn ((lt_div_iff₀ hfpos).2 h)
        have hb := hf hxq.le
        rw [rational] at hb
        exact (not_lt_of_ge hb) ((lt_div_iff₀ hfpos).1 hq)
      · by_contra! h
        obtain ⟨q, hq, hqx⟩ := exists_rat_btwn ((div_lt_iff₀ hfpos).2 h)
        have hb := hf hqx.le
        rw [rational] at hb
        exact (not_lt_of_ge hb) ((div_lt_iff₀ hfpos).1 hq)
  · let p : Submodule ℚ ℝ := Submodule.span ℚ {1}
    have hnot : Real.sqrt 2 ∉ p := by
      intro h
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
      exact irrational_sqrt_two ⟨q, by simpa [Rat.smul_def] using hq⟩
    obtain ⟨l, hl, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    let f : ℝ →ₗ[ℚ] ℝ := (Algebra.linearMap ℚ ℝ).comp l
    have hp : l 1 = 0 := by
      have himage : l 1 ∈ p.map l :=
        Submodule.mem_map.mpr ⟨1, Submodule.mem_span_singleton_self _, rfl⟩
      simpa [hmap] using himage
    have hf : f 1 = 0 := by simp [f, hp]
    refine ⟨f, 0, fun q => by simp [rational, hf], ?_⟩
    simpa [f] using hl
