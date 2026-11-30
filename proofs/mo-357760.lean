import OMAStatements.S_mo_357760
import Mathlib

open Bornology Set OMA.S_mo_357760
open scoped Pointwise

private theorem seminorm_bounded {E : Type} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {s : Set E} (hs : IsVonNBounded ℝ s)
    (p : Seminorm ℝ E) (hp : Continuous p) : ∃ r : ℝ, ∀ x ∈ s, p x ≤ r := by
  have hU : p ⁻¹' Iio 1 ∈ nhds (0 : E) :=
    (isOpen_Iio.preimage hp).mem_nhds (by simp)
  obtain ⟨r, hr, hsr⟩ := (hs hU).exists_pos
  refine ⟨r, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hsr r (by simp [Real.norm_eq_abs, abs_of_pos hr]) hx
  rw [map_smul_eq_mul p, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le (le_of_lt hy)

theorem OMA.solution : type_of% @OMA.S_mo_357760.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E F _ _ _ _ _ _ _ _ _ U f h s hsub hs
    let hp := PolynormableSpace.withSeminorms ℝ F
    apply (hp.image_isVonNBounded_iff_seminorm_bounded f).mpr
    intro i
    obtain ⟨q, ω, hq, hω, hωn, hf⟩ := h _ (hp.continuous_seminorm i)
    obtain ⟨r, hr⟩ := seminorm_bounded hs q hq
    exact ⟨ω r + 1, by linarith [show 0 ≤ ω r from hωn r],
      fun x hx => lt_of_le_of_lt ((hf x (hsub hx)).trans (hω (hr x hx))) (by linarith)⟩
  · intro E F _ _ _ _ _ U f h p hp
    let A (r : ℝ) := insert 0 (p '' (f '' (U ∩ Metric.closedBall 0 r)))
    have bdd (r : ℝ) : BddAbove (A r) := by
      have hb := h (U ∩ Metric.closedBall (0 : E) r) inter_subset_left
        ((NormedSpace.isVonNBounded_iff ℝ).mpr (Metric.isBounded_closedBall.subset inter_subset_right))
      obtain ⟨v, hv⟩ := seminorm_bounded hb p hp
      refine ⟨max 0 v, ?_⟩
      intro y hy
      rcases mem_insert_iff.mp hy with rfl | ⟨z, hz, rfl⟩
      · exact le_max_left _ _
      · exact (hv z hz).trans (le_max_right _ _)
    refine ⟨normSeminorm ℝ E, fun r => sSup (A r), continuous_norm, ?_, ?_, ?_⟩
    · intro a b hab
      apply csSup_le_csSup (bdd b) ⟨0, mem_insert _ _⟩
      exact insert_subset_insert (image_mono (image_mono (inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hab))))
    · exact fun r => le_csSup (bdd r) (mem_insert _ _)
    · intro x hx
      apply le_csSup (bdd _)
      apply mem_insert_of_mem
      exact ⟨f x, ⟨x, ⟨hx, by simp [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩, rfl⟩
  · let f (x : ℕ → ℝ) := x (⌊|x 0|⌋₊ + 1)
    refine ⟨f, ?_, ?_⟩
    · intro s _ hs
      have hb (i : ℕ) := (NormedSpace.image_isVonNBounded_iff ℝ).mp (isVonNBounded_pi_iff.mp hs i)
      choose R hR using hb
      let N := ⌊R 0⌋₊ + 1
      refine (NormedSpace.image_isVonNBounded_iff ℝ).mpr
        ⟨∑ i ∈ Finset.range (N + 1), |R i|, fun x hx => ?_⟩
      have hi : ⌊|x 0|⌋₊ + 1 ∈ Finset.range (N + 1) := by
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add_right
          (Nat.floor_mono (by simpa [Real.norm_eq_abs] using hR 0 x hx)) _))
      exact (hR _ x hx).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun i _ => abs_nonneg (R i)) hi))
    · intro h
      obtain ⟨q, ω, hq, hw, _, hf⟩ := h (normSeminorm ℝ ℝ) continuous_norm
      have ho : IsOpen (q ⁻¹' Iio 1) := isOpen_Iio.preimage hq
      obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp ho 0 (by simp)
      let N := I.sup id
      let k := N + 1
      have hk : k ∉ I := fun hk => (Nat.not_succ_le_self N) (Finset.le_sup (f := id) hk)
      have htail (r : ℝ) : q (Pi.single k r) < 1 := by
        apply hsub
        intro i hi
        have hn : i ≠ k := fun he => hk (he ▸ hi)
        simpa [Pi.single_eq_of_ne hn] using (hV i hi).2
      have hzero (r : ℝ) : q (Pi.single k r) = 0 := by
        set z : ℕ → ℝ := Pi.single k r with hz
        by_contra hn
        have hpz := lt_of_le_of_ne (apply_nonneg q z) (Ne.symm hn)
        have he : (q z)⁻¹ • z = Pi.single k ((q z)⁻¹ * r) := by
          rw [hz]
          ext i
          by_cases hi : i = k <;> simp [hi, Pi.single_eq_of_ne]
        have hqz : q ((q z)⁻¹ • z) = 1 := by
          rw [map_smul_eq_mul q, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpz), inv_mul_cancel₀ hn]
        exact (not_lt_of_ge hqz.ge) (he.symm ▸ htail ((q z)⁻¹ * r))
      let a : ℕ → ℝ := Pi.single 0 (N : ℝ)
      let r := ω (q a) + 1
      let x := a + Pi.single k r
      have hbound : q x ≤ q a := by
        have := map_add_le_add q a (Pi.single k r)
        simpa only [hzero, add_zero] using this
      have hx0 : x 0 = (N : ℝ) := by simp [x, a, k, Pi.single_eq_of_ne]
      have hxk : x k = r := by simp [x, a, k, Pi.single_eq_of_ne]
      have hfx : f x = r := by simpa [f, hx0, abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N), k] using hxk
      have hlim := (hf x (mem_univ _)).trans (hw hbound)
      rw [hfx] at hlim
      change ‖r‖ ≤ ω (q a) at hlim
      have := (le_abs_self r).trans (by simpa [Real.norm_eq_abs] using hlim)
      linarith
