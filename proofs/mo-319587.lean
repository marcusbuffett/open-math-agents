import OMAStatements.S_mo_319587
import Mathlib

open OMA.S_mo_319587

open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_319587.main := by
  intro f
  have lower (x r : ℝ) (n : ℕ) (a b : Metric.ball x r) :
      edist (f n a) (f n b) ≤ ballOscillation f x r := by
    unfold ballOscillation
    exact le_iSup_of_le n (le_iSup_of_le a (le_iSup (fun z : Metric.ball x r => edist (f n a) (f n z)) b))
  have ball_mono {x y r s : ℝ} (h : Metric.ball x r ⊆ Metric.ball y s) :
      ballOscillation f x r ≤ ballOscillation f y s := by
    unfold ballOscillation
    refine iSup_le fun n => iSup_le fun a => iSup_le fun b => ?_
    exact lower y s n ⟨a, h a.2⟩ ⟨b, h b.2⟩
  have small {x : ℝ} {e : ℝ≥0∞} (h : localOscillation f x < e) :
      ∃ r : {r : ℝ // 0 < r}, ballOscillation f x r < e :=
    iInf_lt_iff.mp h
  constructor
  · rw [upperSemicontinuous_iff_isOpen_preimage]
    intro e
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r, hr⟩ := small hx
    refine ⟨r / 2, half_pos r.2, ?_⟩
    intro y hy
    have hsub : Metric.ball y ((r : ℝ) / 2) ⊆ Metric.ball x r := by
      intro z hz
      have h₁ := Metric.mem_ball.mp hy
      have h₂ := Metric.mem_ball.mp hz
      apply Metric.mem_ball.mpr
      linarith [dist_triangle z y x]
    change localOscillation f y < e
    unfold localOscillation
    exact lt_of_le_of_lt (le_trans
      (iInf_le _ ⟨(r : ℝ) / 2, half_pos r.2⟩) (ball_mono hsub)) hr
  · intro x
    rw [Metric.equicontinuousAt_iff]
    constructor
    · intro h ε hε
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
      obtain ⟨r, hr⟩ := small (x := x) (e := ENNReal.ofReal ε) (by rwa [h])
      refine ⟨r, r.2, ?_⟩
      intro y hy n
      have hx : x ∈ Metric.ball x r := Metric.mem_ball_self r.2
      have hc : edist (f n x) (f n y) ≤ ballOscillation f x r :=
        lower x r n ⟨x, hx⟩ ⟨y, hy⟩
      exact edist_lt_ofReal.mp (lt_of_le_of_lt hc hr)
    · intro h
      apply le_antisymm _ bot_le
      apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      change localOscillation f x ≤ 0 + (ε : ℝ≥0∞)
      rw [zero_add]
      have hεr : 0 < (ε : ℝ) := by exact_mod_cast hε
      obtain ⟨r, hr, hbound⟩ := h ((ε : ℝ) / 2) (half_pos hεr)
      unfold localOscillation
      refine (iInf_le _ ⟨r, hr⟩).trans ?_
      unfold ballOscillation
      refine iSup_le fun n => iSup_le fun y => iSup_le fun z => ?_
      rw [edist_dist]
      apply ENNReal.ofReal_le_coe.mpr
      have hy := hbound y y.2 n
      have hz := hbound z z.2 n
      rw [dist_comm] at hy
      linarith [dist_triangle (f n (y : ℝ)) (f n x) (f n (z : ℝ))]
