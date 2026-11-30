import OMAStatements.S_mo_252461

open OMA.S_mo_252461
open scoped BigOperators

open Set

theorem OMA.solution : type_of% @OMA.S_mo_252461.main := by
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let T : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
  change ContinuousOn squarePower S ∧ squarePower '' S = T ∧ _
  refine ⟨?_, ?_, by norm_num [squarePower], ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let x (p : S) := p.val.1
    let y (p : S) := p.val.2
    have hx : Continuous x := continuous_fst.comp continuous_subtype_val
    have hy : Continuous y := continuous_snd.comp continuous_subtype_val
    change Continuous (fun p : S =>
      if y p ≤ x p then
        if 2 * y p ≤ x p then (x p, 4 * y p - x p) else (3 * x p - 4 * y p, x p)
      else if y p ≤ 2 * x p then (-y p, 4 * x p - 3 * y p) else (y p - 4 * x p, -y p))
    refine Continuous.if_le ?_ ?_ hy hx ?_
    · have hy₂ : Continuous (fun p : S => 2 * y p) := by fun_prop
      refine Continuous.if_le ?_ ?_ hy₂ hx ?_
      · fun_prop
      · fun_prop
      · intro p hp
        exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)
    · have hx₂ : Continuous (fun p : S => 2 * x p) := by fun_prop
      refine Continuous.if_le ?_ ?_ hy hx₂ ?_
      · fun_prop
      · fun_prop
      · intro p hp
        exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)
    · intro p hp
      have hnon : 0 ≤ x p := p.property.1.1
      by_cases h0 : x p = 0
      · simp [hp, h0]
      · have hpos : 0 < x p := lt_of_le_of_ne hnon (Ne.symm h0)
        simp [hp, show ¬ 2 * x p ≤ x p by linarith,
          show x p ≤ 2 * x p by linarith]
        constructor <;> ring
  · ext q
    rcases q with ⟨u, v⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, he⟩
      rw [← he]
      unfold squarePower
      dsimp only
      split_ifs with h h₁ h₂ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
      by_cases h₁ : -u ≤ v ∧ v ≤ u
      · refine ⟨(u, (v + u) / 4), ⟨⟨by linarith [h₁.1, h₁.2], hu1⟩,
          ⟨by linarith [h₁.1], by linarith⟩⟩, ?_⟩
        simp only [squarePower]
        rw [if_pos (by linarith [h₁.1, h₁.2]), if_pos (by linarith [h₁.2])]
        exact Prod.ext rfl (by dsimp; ring)
      by_cases h₂ : -v ≤ u ∧ u < v
      · obtain ⟨h₂a, h₂b⟩ := h₂
        refine ⟨(v, (3 * v - u) / 4), ⟨⟨by linarith, hv1⟩,
          ⟨by linarith, by linarith⟩⟩, ?_⟩
        simp only [squarePower]
        rw [if_pos (by linarith), if_neg (by linarith)]
        exact Prod.ext (by dsimp; ring) rfl
      by_cases h₃ : u ≤ v ∧ v < -u
      · obtain ⟨h₃a, h₃b⟩ := h₃
        refine ⟨((v - 3 * u) / 4, -u), ⟨⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩⟩, ?_⟩
        simp only [squarePower]
        rw [if_neg (by linarith), if_pos (by linarith)]
        exact Prod.ext (by dsimp; ring) (by dsimp; ring)
      have hsa : v < u := by
        by_contra! huv
        rcases huv.eq_or_lt with he | hlt
        · by_cases h0 : 0 ≤ u
          · exact h₁ ⟨by linarith, by linarith⟩
          · exact h₃ ⟨huv, by linarith⟩
        · by_cases htop : -v ≤ u
          · exact h₂ ⟨htop, hlt⟩
          · exact h₃ ⟨huv, by linarith⟩
      have hsb : u < -v := by
        by_contra! h
        exact h₁ ⟨by linarith, hsa.le⟩
      refine ⟨((-v - u) / 4, -v), ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩, ?_⟩
      simp only [squarePower]
      rw [if_neg (by linarith), if_neg (by linarith)]
      exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  · intro t ht
    by_cases h : t = 0
    · subst t
      rfl
    · have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h)
      simp [squarePower, ht'.le, show ¬ t ≤ 0 by linarith]
