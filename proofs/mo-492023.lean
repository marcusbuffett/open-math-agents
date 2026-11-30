import OMAStatements.S_mo_492023

open OMA.S_mo_492023 Set Filter MeasureTheory
open scoped Topology ENNReal

private theorem leftLim_of_prehistory (h : ℝ → ℝ) (a t : ℝ)
    (ht : t ≤ 0) (hh : ∀ x < 0, h x = a) : Function.leftLim h t = a := by
  apply leftLim_eq_of_tendsto
  have hev : (fun _ : ℝ => a) =ᶠ[𝓝[<] t] h := by
    filter_upwards [self_mem_nhdsWithin (a := t) (s := Iio t)] with x hx
    exact (hh x (hx.trans_le ht)).symm
  exact tendsto_const_nhds.congr' hev

theorem OMA.solution : type_of% @OMA.S_mo_492023.main := by
  intro g a ha
  let h : ℝ → ℝ := fun t => if t < 0 then a else g t
  have hm : Monotone h := by
    intro x y hxy
    by_cases hy : y < 0
    · simp [h, hy, hxy.trans_lt hy]
    · by_cases hx : x < 0
      · simpa [h, hx, hy] using ha.trans (g.mono (le_of_not_gt hy))
      · simpa [h, hx, hy] using g.mono hxy
  have hcont (t : ℝ) : ContinuousWithinAt h (Ici t) t := by
    by_cases ht : t < 0
    · have hev : h =ᶠ[𝓝[≥] t] fun _ => a := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with x hx
        exact if_pos hx
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (if_pos ht)
    · exact (g.right_continuous t).congr
        (fun x hx => if_neg (not_lt.mpr ((le_of_not_gt ht).trans hx))) (if_neg ht)
  let G : StieltjesFunction ℝ := ⟨h, hm, hcont⟩
  let f := Function.leftLim h
  have hf : LeftControl g a f := by
    refine ⟨hm.leftLim, fun t => continuousWithinAt_leftLim_Iic (hm.tendsto_leftLim t),
      fun t ht => leftLim_of_prehistory h a t ht (fun _ hx => if_pos hx), ?_⟩
    intro t ht
    calc
      Function.rightLim f t = Function.rightLim h t :=
        rightLim_leftLim (hm.tendsto_rightLim t)
      _ = G t := G.rightLim_eq t
      _ = g t := if_neg (not_lt.mpr ht)
  refine ⟨f, ⟨hf, G.measure, inferInstance, ?_, ?_⟩, ?_⟩
  · exact G.measure_Ico
  · rw [G.measure_singleton]
    change ENNReal.ofReal (h 0 - f 0) = ENNReal.ofReal (g 0 - a)
    rw [hf.2.2.1 0 le_rfl]
    simp [h]
  · rintro f' ⟨⟨hf'm, hf'c, hf'a, hf'r⟩, _⟩
    have hRight : Function.rightLim f' = h := by
      funext t
      by_cases ht : t < 0
      · have hev : (fun _ : ℝ => a) =ᶠ[𝓝[>] t] f' := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with x hx
          exact (hf'a x hx.le).symm
        exact (rightLim_eq_of_tendsto (tendsto_const_nhds.congr' hev)).trans
          (if_pos ht).symm
      · exact (hf'r t (le_of_not_gt ht)).trans (if_neg ht).symm
    funext t
    calc
      f' t = Function.leftLim f' t := (hf'c t).leftLim_eq.symm
      _ = Function.leftLim (Function.rightLim f') t :=
        (leftLim_rightLim (hf'm.tendsto_leftLim t)).symm
      _ = f t := by rw [hRight]
