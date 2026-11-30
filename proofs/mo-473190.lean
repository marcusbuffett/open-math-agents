import OMAStatements.S_mo_473190

open MeasureTheory Set OMA.S_mo_473190

theorem OMA.solution : type_of% @OMA.S_mo_473190.main := by
  have hD (w h : ℝ) (hw : 0 < w) (hh : 0 < h) : delzantRectangle w h :=
    ⟨hw, hh, fun x y => by cases x <;> cases y <;> norm_num [inward]⟩
  refine ⟨1, 4, 2, 2, hD _ _ (by norm_num) (by norm_num),
    hD _ _ (by norm_num) (by norm_num), ?_, ?_⟩
  · unfold rectangle
    change (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 4) =
      (volume.prod volume) (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2)
    rw [Measure.prod_prod, Measure.prod_prod]
    norm_num [Real.volume_Icc]
  · rintro ⟨a, b, c, d, z, hinj, h⟩
    have hx : (0, 0) ∈ rectangle 1 4 := by norm_num [rectangle]
    have hy : (0, 4) ∈ rectangle 1 4 := by norm_num [rectangle]
    have hx' : intAffine a b c d z (0, 0) ∈ rectangle 2 2 := by
      rw [← h]
      exact mem_image_of_mem _ hx
    have hy' : intAffine a b c d z (0, 4) ∈ rectangle 2 2 := by
      rw [← h]
      exact mem_image_of_mem _ hy
    rcases hx' with ⟨⟨hx₁, hx₂⟩, ⟨hx₃, hx₄⟩⟩
    rcases hy' with ⟨⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩
    norm_num [intAffine] at hx₁ hx₂ hx₃ hx₄ hy₁ hy₂ hy₃ hy₄
    have hb₀ : (-1 : ℝ) < (b : ℝ) := by linarith
    have hb₁ : (b : ℝ) < 1 := by linarith
    have hd₀ : (-1 : ℝ) < (d : ℝ) := by linarith
    have hd₁ : (d : ℝ) < 1 := by linarith
    have hb : b = 0 := by
      have hl : (-1 : ℤ) < b := by exact_mod_cast hb₀
      have hr : b < (1 : ℤ) := by exact_mod_cast hb₁
      omega
    have hd : d = 0 := by
      have hl : (-1 : ℤ) < d := by exact_mod_cast hd₀
      have hr : d < (1 : ℤ) := by exact_mod_cast hd₁
      omega
    have he' : intAffine a b c d z (0, 0) = intAffine a b c d z (0, 4) := by
      simp [intAffine, hb, hd]
    have he := hinj he'
    have hzero := congrArg Prod.snd he
    norm_num at hzero
