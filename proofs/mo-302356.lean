import OMAStatements.S_mo_302356
import Mathlib

open Filter Set
open scoped ContDiff Topology
open OMA.S_mo_302356

theorem OMA.solution : type_of% @OMA.S_mo_302356.main := by
  rintro ⟨P, hP⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : TestFunction := ⟨b, b.contDiff, b.hasCompactSupport⟩
  let u := (P (P f)).val
  have hu : ContDiff ℝ ∞ u := (P (P f)).property.1
  have hc : IsCompact (tsupport u) := (P (P f)).property.2
  obtain ⟨l, hl⟩ := hc.bddBelow
  obtain ⟨r, hr⟩ := hc.bddAbove
  let a := min l 0 - 1
  let c := max r 0 + 1
  have ha : a < l := by
    dsimp [a]
    linarith [min_le_left l 0]
  have hcr : r < c := by
    dsimp [c]
    linarith [le_max_left r 0]
  have ha0 : a < 0 := by
    dsimp [a]
    linarith [min_le_right l 0]
  have hc0 : 0 < c := by
    dsimp [c]
    linarith [le_max_right r 0]
  have za : u =ᶠ[𝓝 a] (fun _ => 0) :=
    (eventually_lt_nhds ha).mono fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => (not_le_of_gt hx) (hl h))
  have zc : u =ᶠ[𝓝 c] (fun _ => 0) :=
    (eventually_gt_nhds hcr).mono fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => (not_le_of_gt hx) (hr h))
  let g := fun x : ℝ => Real.exp x * (deriv u x - u x)
  have hdu : Differentiable ℝ (deriv u) :=
    (contDiff_infty_iff_deriv.mp hu).2.differentiable (by simp)
  have hu' : Differentiable ℝ u := hu.differentiable (by simp)
  have dg (x : ℝ) : HasDerivAt g (-(Real.exp x * b x)) x := by
    have hx : u x - deriv (deriv u) x = b x := hP f x
    have he : Real.exp x * (deriv u x - u x) +
        Real.exp x * (deriv (deriv u) x - deriv u x) = -(Real.exp x * b x) := by
      nlinarith [congrArg (fun y => Real.exp x * y) hx]
    rw [← he]
    exact (Real.hasDerivAt_exp x).mul ((hdu x).hasDerivAt.sub (hu' x).hasDerivAt)
  have hg : Antitone g :=
    antitone_of_deriv_nonpos (fun x => (dg x).differentiableAt) fun x => by
      rw [(dg x).deriv]
      exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos x).le (b.nonneg' x))
  have ga : g a = 0 := by simp [g, za.eq_of_nhds, za.deriv_eq]
  have gc : g c = 0 := by simp [g, zc.eq_of_nhds, zc.deriv_eq]
  have gz : g =ᶠ[𝓝 0] (fun _ => 0) :=
    ((eventually_gt_nhds ha0).and (eventually_lt_nhds hc0)).mono fun x hx =>
      le_antisymm (ga ▸ hg hx.1.le) (gc ▸ hg hx.2.le)
  have hz : deriv g 0 = 0 := gz.deriv_eq.trans (by simp)
  rw [(dg 0).deriv, Real.exp_zero, one_mul,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at hz
  norm_num at hz
