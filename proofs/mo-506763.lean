import OMAStatements.S_mo_506763

open OMA.S_mo_506763 Set Filter Metric
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_506763.main := by
  intro X _ Ω J η hΩ hη hz
  classical
  constructor
  · let d : X → ℝ := if Ωᶜ.Nonempty then (fun x => infDist x Ωᶜ) else fun _ => 1
    have hdc : Continuous d := by
      by_cases h : Ωᶜ.Nonempty
      · simpa [d, h] using continuous_infDist_pt (s := Ωᶜ)
      · simp [d, h, continuous_const]
    have hd₀ (x : X) : 0 ≤ d x := by
      by_cases h : Ωᶜ.Nonempty
      · simp [d, h, infDist_nonneg]
      · simp [d, h]
    have hdpos (x : X) (hx : x ∈ Ω) : 0 < d x := by
      by_cases h : Ωᶜ.Nonempty
      · simpa [d, h] using (hΩ.isClosed_compl.notMem_iff_infDist_pos h).mp
          (show x ∉ Ωᶜ by simpa)
      · simp [d, h]
    let p (x : X) := d x + ∑ j, |η j x|
    have hp₀ (x : X) : 0 ≤ p x :=
      add_nonneg (hd₀ x) (Finset.sum_nonneg fun j _ => abs_nonneg _)
    have hpc : ContinuousOn p (closure Ω) :=
      hdc.continuousOn.add (continuousOn_finsetSum _ (fun j _ => (hη j).abs))
    refine ⟨fun x => Real.sqrt (p x), Real.continuous_sqrt.comp_continuousOn hpc, ?_, ?_, ?_⟩
    · intro x hx
      exact Real.sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (hdpos x hx)
        (Finset.sum_nonneg fun j _ => abs_nonneg _))
    · intro x hx
      have hNonempty : Ωᶜ.Nonempty := ⟨x, hx.2⟩
      have hd : d x = 0 := by
        simp [d, hNonempty, infDist_zero_of_mem (show x ∈ Ωᶜ from hx.2)]
      simp [p, hd, hz _ x hx]
    · intro j x _
      rw [Real.sq_sqrt (hp₀ x)]
      have hj : |η j x| ≤ ∑ i, |η i x| :=
        Finset.single_le_sum (fun i _ => abs_nonneg (η i x)) (Finset.mem_univ j)
      exact hj.trans (le_add_of_nonneg_left (hd₀ x))
  · rintro φ ⟨hc, hpos, hzero, hbound⟩ j
    constructor
    · intro x hx
      by_cases h : x ∈ Ω
      · exact (hη j x hx).div (hc x hx) (ne_of_gt (hpos x h))
      · have hφx : φ x = 0 := hzero x ⟨hx, h⟩
        have ht : Tendsto φ (𝓝[closure Ω] x) (𝓝 0) := by simpa [ContinuousWithinAt, hφx] using hc x hx
        have hev : ∀ᶠ y in 𝓝[closure Ω] x, ‖η j y / φ y‖ ≤ φ y := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          by_cases hIn : y ∈ Ω
          · simp only [Real.norm_eq_abs, abs_div, abs_of_pos (hpos y hIn)]
            apply (div_le_iff₀ (hpos y hIn)).mpr
            simpa [pow_two] using hbound j y hIn
          · simp [hzero y ⟨hy, hIn⟩]
        change Tendsto (fun y => η j y / φ y) (𝓝[closure Ω] x) (𝓝 (η j x / φ x))
        simpa [hφx] using squeeze_zero_norm' hev ht
    · intro x hx
      simp [hzero x hx]
