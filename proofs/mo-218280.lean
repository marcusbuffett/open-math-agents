import OMAStatements.S_mo_218280
import Mathlib

open OMA.S_mo_218280

private noncomputable def radius (ρ : LevelDistance) (n : ℕ) : ℝ :=
  (Finset.univ.sup
    (fun p : {x : DyckWord // x.semilength = n} × {x : DyckWord // x.semilength = n} =>
      ρ.dist p.1.val p.2.val) : ℕ) + 1

private noncomputable def penalty (x : DyckWord) : ℝ := 1 / (1 + depth x)

theorem OMA.solution : type_of% @OMA.S_mo_218280.main := by
  intro ρ
  let d (x y : DyckWord) : ℝ :=
    if x.semilength = y.semilength then ρ.dist x y
    else radius ρ x.semilength + radius ρ y.semilength + penalty x + penalty y
  have hr (n : ℕ) : 0 < radius ρ n := by unfold radius; positivity
  have hp (x : DyckWord) : 0 ≤ penalty x := by unfold penalty; positivity
  have hp1 (x : DyckWord) : penalty x ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hn : (0 : ℝ) ≤ depth x := Nat.cast_nonneg _
    linarith
  have hbound {x y : DyckWord} (h : x.semilength = y.semilength) :
      (ρ.dist x y : ℝ) ≤ radius ρ x.semilength := by
    unfold radius
    have hs : ρ.dist x y ≤ Finset.univ.sup
        (fun p : {a : DyckWord // a.semilength = x.semilength} ×
            {a : DyckWord // a.semilength = x.semilength} => ρ.dist p.1.val p.2.val) :=
      let b : {a : DyckWord // a.semilength = x.semilength} ×
          {a : DyckWord // a.semilength = x.semilength} := (⟨x, rfl⟩, ⟨y, h.symm⟩)
      Finset.le_sup (f := fun p => ρ.dist p.1.val p.2.val) (b := b) (Finset.mem_univ b)
    exact (Nat.cast_le.mpr hs).trans (le_add_of_nonneg_right zero_le_one)
  have hlip {x y : DyckWord} (h : x.semilength = y.semilength) :
      penalty x ≤ (ρ.dist x y : ℝ) + penalty y := by
    by_cases he : x = y
    · subst y
      simp [ρ.self]
    · have h1 : (1 : ℝ) ≤ ρ.dist x y := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => he (ρ.eq_of_zero x y h hz))
      linarith [hp1 x, hp y]
  have deeper (x y z : DyckWord) (hxy : x.semilength ≠ y.semilength)
      (hyz : y.semilength = z.semilength) (hh : depth z < depth y) : d x y < d x z := by
    have hxz : x.semilength ≠ z.semilength := fun h => hxy (h.trans hyz.symm)
    have hpen : penalty y < penalty z := by
      unfold penalty
      apply one_div_lt_one_div_of_lt (by positivity)
      have hreal : (depth z : ℝ) < depth y := by exact_mod_cast hh
      linarith
    simp only [d, if_neg hxy, if_neg hxz, hyz]
    linarith
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, deeper, ?_⟩
  · intro x y
    unfold d
    split
    · positivity
    · linarith [hr x.semilength, hr y.semilength, hp x, hp y]
  · intro x y
    constructor
    · intro h
      by_cases hxy : x.semilength = y.semilength
      · exact ρ.eq_of_zero x y hxy (by simpa [d, hxy] using h)
      · simp only [d, if_neg hxy] at h
        linarith [hr x.semilength, hr y.semilength, hp x, hp y]
    · rintro rfl
      simp [d, ρ.self]
  · intro x y
    by_cases hxy : x.semilength = y.semilength
    · simp [d, hxy, ρ.symm x y hxy]
    · simp only [d, if_neg hxy, if_neg (Ne.symm hxy)]
      ring
  · intro x y z
    by_cases hxy : x.semilength = y.semilength
    · by_cases hyz : y.semilength = z.semilength
      · simp only [d, if_pos hxy, if_pos hyz, if_pos (hxy.trans hyz), ← Nat.cast_add]
        exact_mod_cast ρ.triangle x y z hxy hyz
      · have hxz : x.semilength ≠ z.semilength := fun h => hyz (hxy.symm.trans h)
        simp only [d, if_pos hxy, if_neg hyz, if_neg hxz, hxy]
        linarith [hlip hxy]
    · by_cases hyz : y.semilength = z.semilength
      · have hxz : x.semilength ≠ z.semilength := fun h => hxy (h.trans hyz.symm)
        simp only [d, if_neg hxy, if_pos hyz, if_neg hxz, hyz]
        have h := hlip hyz.symm
        rw [ρ.symm z y hyz.symm] at h
        linarith
      · by_cases hxz : x.semilength = z.semilength
        · simp only [d, if_neg hxy, if_neg hyz, if_pos hxz]
          linarith [hbound hxz, hr y.semilength, hr z.semilength, hp x, hp y, hp z]
        · simp only [d, if_neg hxy, if_neg hyz, if_neg hxz]
          linarith [hr y.semilength, hp y]
  · intro x y h
    simp [d, h]
  · exact deeper _ _ _ (by decide) (by decide) (by decide)
