import OMAStatements.S_arxiv_2502_01466

open MeasureTheory Set Function
open scoped ENNReal
open OMA.S_arxiv_2502_01466

namespace TransmissionProof

private theorem support_sq {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (h : HasCompactSupport f) : HasCompactSupport (fun p ↦ f p ^ 2) := by
  rw [show (fun p ↦ f p ^ 2) = f * f by ext p; simp [pow_two]]
  exact h.mul_right

private theorem vertical_bound (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (k : ℝ) (hk : 0 < k) (y : ℝ) :
    g y ^ 2 ≤ ∫ t, k * g t ^ 2 + (deriv g t) ^ 2 / k := by
  let q := fun t ↦ k * g t ^ 2 + (deriv g t) ^ 2 / k
  have hgc : Continuous g := hg.continuous
  have hdc : Continuous (deriv g) := hg.continuous_deriv_one
  have hq : Integrable q := by
    apply Continuous.integrable_of_hasCompactSupport
    · dsimp [q]
      fun_prop
    · have h1 := (support_sq hc).mul_left (f := fun _ ↦ k)
      have h2 := (support_sq hc.deriv).mul_right (f' := fun _ ↦ k⁻¹)
      rw [show q = ((fun _ ↦ k) * (fun p ↦ g p ^ 2)) +
          ((fun p ↦ deriv g p ^ 2) * (fun _ ↦ k⁻¹)) by ext t; simp [q, div_eq_mul_inv]]
      exact h1.add h2
  have hg2 := (support_sq hc).integral_Iic_deriv_eq (hg.pow 2) y
  have hderiv (t : ℝ) : deriv (fun s ↦ g s ^ 2) t = 2 * g t * deriv g t := by
    have ht := ((hg.differentiable (by norm_num) t).hasDerivAt.pow 2).deriv
    change deriv (fun s ↦ g s ^ 2) t = _ at ht
    rw [ht]
    ring
  rw [← hg2]
  have hgi : Integrable (deriv (fun t ↦ g t ^ 2)) := (hg.pow 2).continuous_deriv_one.integrable_of_hasCompactSupport (support_sq hc).deriv
  refine (setIntegral_mono_on hgi.integrableOn hq.integrableOn measurableSet_Iic ?_).trans ?_
  · intro t _
    rw [hderiv]
    dsimp [q]
    have h := sq_nonneg (k * g t - deriv g t)
    have he : k * ((deriv g t) ^ 2 / k) = (deriv g t) ^ 2 := by
      field_simp
    apply le_of_mul_le_mul_left (a := k) _ hk
    rw [mul_add, he]
    nlinarith
  · exact setIntegral_le_integral hq (ae_of_all _ (fun t ↦ by dsimp [q]; positivity))


private theorem support_slice {f : Plane → ℝ} (hf : HasCompactSupport f) (x : ℝ) :
    HasCompactSupport (fun y : ℝ ↦ f (x, y)) := by
  obtain ⟨R, hR⟩ := hf.isBounded.subset_closedBall (0 : Plane)
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-R) R) isCompact_Icc
  intro y hy
  have h := hR (subset_closure (show (x, y) ∈ support f from hy))
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at h
  exact abs_le.mp (by simpa using (le_max_right ‖x‖ ‖y‖).trans h)

private theorem slice_deriv {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    deriv (fun t : ℝ ↦ f (x, t)) y = fderiv ℝ f (x, y) (0, 1) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact ((hf.differentiable (by norm_num) (x, y)).hasFDerivAt.comp_hasDerivAt y hlin).deriv

private theorem energy_integrable {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) : Integrable (energyDensity f) := by
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  apply Continuous.integrable_of_hasCompactSupport
  · unfold energyDensity
    fun_prop
  · exact (support_sq (hc.fderiv_apply ℝ (1, 0))).add (support_sq (hc.fderiv_apply ℝ (0, 1)))

theorem strip_bound {D : Set Plane} (h : ℝ) (hh : 0 < h)
    (hD : D ⊆ (univ : Set ℝ) ×ˢ Ioo (-h) h) (k : ℝ) (hk : 0 < k) (hsmall : 4 * h * k ≤ 1) :
    IsSubcritical D k := by
  intro f hf hc
  let q (p : Plane) := k * f p ^ 2 + energyDensity f p / k
  have hfi : Integrable (fun p ↦ f p ^ 2) :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (support_sq hc)
  have hei := energy_integrable hf hc
  have hqi : Integrable q := (hfi.const_mul k).add (hei.div_const k)
  have hq (p : Plane) : 0 ≤ q p := by unfold q energyDensity; positivity
  have hbound (x y : ℝ) (hqsec : Integrable (fun t : ℝ ↦ q (x, t))) : f (x, y) ^ 2 ≤ ∫ t, q (x, t) := by
    have hslice : ContDiff ℝ 1 (fun y : ℝ ↦ f (x, y)) := hf.comp (by fun_prop)
    have hcompact := support_slice hc x
    have hpoint := vertical_bound _ hslice hcompact k hk y
    simp_rw [slice_deriv hf x] at hpoint
    apply hpoint.trans
    apply integral_mono_of_nonneg
    · exact ae_of_all _ (by intro t; positivity)
    · exact hqsec
    · exact ae_of_all _ (by intro t; unfold q energyDensity; exact add_le_add le_rfl ((div_le_div_iff_of_pos_right hk).2 (le_add_of_nonneg_left (sq_nonneg _))))
  have hslice :
      ∫ p in (univ : Set ℝ) ×ˢ Ioo (-h) h, f p ^ 2 ≤
        (2 * h) * (∫ p, q p) := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by simpa [← Measure.volume_eq_prod] using hfi.integrableOn)]
    simp only [Measure.restrict_univ]
    rw [integral_prod _ (by simpa [← Measure.volume_eq_prod] using hqi),
      ← integral_const_mul]
    apply integral_mono_ae
    · have hfr : IntegrableOn (fun p : Plane ↦ f p ^ 2)
          ((univ : Set ℝ) ×ˢ Ioo (-h) h) ((volume : Measure ℝ).prod volume) := hfi.integrableOn
      rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hfr
      exact hfr.integral_prod_left
    · exact hqi.integral_prod_left.const_mul _
    · filter_upwards [hfi.prod_right_ae, hqi.prod_right_ae] with x hx hqx
      have hb := setIntegral_mono_on (s := Ioo (-h) h) hx.integrableOn (integrableOn_const (by simp))
        measurableSet_Ioo (fun y _ ↦ hbound x y hqx)
      have htwo : h + h = 2 * h := by ring
      simpa [integral_const, measureReal_def, Real.volume_Ioo, sub_neg_eq_add,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ h + h), htwo,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * h), ENNReal.toReal_ofReal hh.le] using hb
  have hm := setIntegral_mono_set (s := D) (hfi.integrableOn (s := (univ : Set ℝ) ×ˢ Ioo (-h) h))
    (ae_of_all _ (fun p ↦ sq_nonneg (f p))) (Filter.Eventually.of_forall hD)
  have hmass := hm.trans hslice
  have hqeval : (∫ p, q p) = k * (∫ p, f p ^ 2) + (∫ p, energyDensity f p) / k := by
    unfold q
    rw [integral_add (hfi.const_mul k) (hei.div_const k), integral_const_mul, integral_div]
  have hnonneg : 0 ≤ (∫ p, q p) := integral_nonneg hq
  unfold quadraticForm
  rw [hqeval] at hmass hnonneg
  have hA := mul_le_mul_of_nonneg_right hmass (show 0 ≤ 2 * k ^ 2 by positivity)
  have hB := mul_le_mul_of_nonneg_right hsmall hnonneg
  have heq : k * (k * (∫ p, f p ^ 2) + (∫ p, energyDensity f p) / k) =
      k ^ 2 * (∫ p, f p ^ 2) + (∫ p, energyDensity f p) := by
    field_simp
  have hh' := mul_le_mul_of_nonneg_left hB hk.le
  rw [one_mul, heq] at hh'
  nlinarith


private noncomputable def ellipseForm (a b : ℝ) (p : Plane) : ℝ := (p.1 / a) ^ 2 + (p.2 / b) ^ 2

def ellipse (a b : ℝ) : Set Plane := {p | ellipseForm a b p < 1}

theorem ellipse_box {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipse a b ⊆ Ioo (-a) a ×ˢ Ioo (-b) b := by
  intro p hp
  change (p.1 / a) ^ 2 + (p.2 / b) ^ 2 < 1 at hp
  have h1 : |p.1 / a| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (p.2 / b)]
  have h2 : |p.2 / b| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (p.1 / a)]
  rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha, one_mul] at h1
  rw [abs_div, abs_of_pos hb, div_lt_iff₀ hb, one_mul] at h2
  exact ⟨abs_lt.mp h1, abs_lt.mp h2⟩

private theorem halfbox_ellipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Ioo (-(a / 2)) (a / 2) ×ˢ Ioo (-(b / 2)) (b / 2) ⊆ ellipse a b := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have ha' : |p.1 / a| < 1 / 2 := by
    rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]
    simpa [div_eq_mul_inv, mul_comm] using (abs_lt.mpr h1 : |p.1| < a / 2)
  have hb' : |p.2 / b| < 1 / 2 := by
    rw [abs_div, abs_of_pos hb, div_lt_iff₀ hb]
    simpa [div_eq_mul_inv, mul_comm] using (abs_lt.mpr h2 : |p.2| < b / 2)
  have h3 : (p.1 / a)^2 < (1/2 : ℝ)^2 := (sq_lt_sq).2 (by simpa using ha')
  have h4 : (p.2 / b)^2 < (1/2 : ℝ)^2 := (sq_lt_sq).2 (by simpa using hb')
  norm_num at h3 h4
  change (p.1 / a) ^ 2 + (p.2 / b) ^ 2 < 1
  linarith

theorem ellipse_region {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AnalyticRegion (ellipse a b) := by
  have hc : Continuous (ellipseForm a b) := by unfold ellipseForm; fun_prop
  refine ⟨isOpen_lt hc continuous_const, ?_, ?_, ?_⟩
  · refine (Metric.isBounded_iff_subset_closedBall (0 : Plane)).2 ⟨max a b, ?_⟩
    intro p hp
    obtain ⟨h1, h2⟩ := ellipse_box ha hb hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le_max (abs_lt.mpr h1).le (abs_lt.mpr h2).le
  · have hs : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2) := (even_two_mul 1).convexOn_pow
    let lx : Plane →ₗ[ℝ] ℝ := a⁻¹ • LinearMap.fst ℝ ℝ ℝ
    let ly : Plane →ₗ[ℝ] ℝ := b⁻¹ • LinearMap.snd ℝ ℝ ℝ
    have hcx : ConvexOn ℝ univ (fun p : Plane ↦ (p.1 / a)^2) := by
      simpa [lx, Function.comp_def, div_eq_mul_inv, mul_comm] using hs.comp_linearMap lx
    have hcy : ConvexOn ℝ univ (fun p : Plane ↦ (p.2 / b)^2) := by
      simpa [ly, Function.comp_def, div_eq_mul_inv, mul_comm] using hs.comp_linearMap ly
    have hconv : Convex ℝ (ellipse a b) := by
      simpa [ellipse, ellipseForm, Pi.add_apply] using (hcx.add hcy).convex_lt 1
    exact hconv.isConnected ⟨(0, 0), by norm_num [ellipse, ellipseForm]⟩
  · intro p hp
    have hp' : ellipseForm a b p = 1 := frontier_lt_subset_eq hc continuous_const hp
    let g := fun x ↦ ellipseForm a b x - 1
    refine ⟨univ, isOpen_univ, mem_univ p, g, ?_, ?_, ?_⟩
    · intro x _
      have h1 : AnalyticAt ℝ (fun p : Plane ↦ p.1) x := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt x
      have h2 : AnalyticAt ℝ (fun p : Plane ↦ p.2) x := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt x
      unfold g ellipseForm
      exact ((((h1.div_const (c := a)).pow 2).add ((h2.div_const (c := b)).pow 2)).sub analyticAt_const)
    · have hg : DifferentiableAt ℝ g p := by unfold g ellipseForm; fun_prop
      have hline : HasDerivAt (fun t : ℝ ↦ (1 + t) • p) p 0 := by
        simpa using (((hasDerivAt_const 0 (1 : ℝ)).add (hasDerivAt_id 0)).smul_const p)
      have hc' : HasDerivAt (fun t : ℝ ↦ g ((1 + t) • p)) (fderiv ℝ g p p) 0 := by
        have hg' : HasFDerivAt g (fderiv ℝ g p) ((1 + (0 : ℝ)) • p) := by
          simpa using hg.hasFDerivAt
        exact hg'.comp_hasDerivAt 0 hline
      have heq : (fun t : ℝ ↦ g ((1 + t) • p)) = (fun t : ℝ ↦ (1 + t)^2 - 1) := by
        ext t
        change (((1 + t) * p.1) / a)^2 + (((1 + t) * p.2) / b)^2 - 1 = _
        have he : (p.1 / a)^2 + (p.2 / b)^2 = 1 := hp'
        simp only [mul_div_assoc]
        linear_combination (1+t)^2 * he
      rw [heq] at hc'
      have hpoly : HasDerivAt (fun t : ℝ ↦ (1 + t)^2 - 1) 2 0 := by
        simpa using ((((hasDerivAt_const 0 (1 : ℝ)).add (hasDerivAt_id 0)).pow 2).sub_const 1)
      intro h
      have hh := hc'.unique hpoly
      rw [h, zero_apply] at hh
      norm_num at hh
    · ext x
      simp [ellipse, g, sub_neg]

theorem ellipse_area {h L : ℝ} (hh : 0 < h) (hL : 0 < L) (hlarge : 4 < L*h) :
    volume (ellipse 1 1) < volume (ellipse L h) := by
  apply lt_of_le_of_lt (measure_mono (ellipse_box (by norm_num) (by norm_num)))
  apply lt_of_lt_of_le _ (measure_mono (halfbox_ellipse hL hh))
  rw [Measure.volume_eq_prod]
  simp only [Measure.prod_prod, Real.volume_Ioo]
  norm_num
  rw [← ENNReal.ofReal_mul hL.le]
  exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < L * h)).2 hlarge

theorem disk_has_negative_form : ∃ k : ℝ, 0 < k ∧ ¬ IsSubcritical (ellipse 1 1) k := by
  let bump : ContDiffBump (0 : Plane) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let f : Plane → ℝ := bump
  have hf : ContDiff ℝ 1 f := bump.contDiff
  have hc : HasCompactSupport f := bump.hasCompactSupport
  have hfs : support f ⊆ ellipse 1 1 := by
    change support (bump : Plane → ℝ) ⊆ ellipse 1 1
    rw [bump.support_eq]
    intro p hp
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hp
    change (p.1 / 1)^2 + (p.2 / 1)^2 < 1
    have h1 : |p.1| < 1 / 2 := (le_max_left _ _).trans_lt hp
    have h2 : |p.2| < 1 / 2 := (le_max_right _ _).trans_lt hp
    simpa using (show p.1^2 + p.2^2 < 1 by
      have ha : p.1^2 < (1/2 : ℝ)^2 := (sq_lt_sq).2 (by simpa using h1)
      have hb : p.2^2 < (1/2 : ℝ)^2 := (sq_lt_sq).2 (by simpa using h2)
      norm_num at ha hb
      linarith)
  have hi : Integrable (fun p ↦ f p ^ 2) :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (support_sq hc)
  have hf0 : f 0 = 1 := bump.one_of_mem_closedBall (by norm_num [bump])
  have hm : 0 < ∫ p, f p ^ 2 :=
    integral_pos_of_integrable_nonneg_nonzero (x := 0) (hf.continuous.pow 2) hi
      (fun p ↦ sq_nonneg _) (by rw [hf0]; norm_num)
  have he : (∫ p in ellipse 1 1, f p ^ 2) = ∫ p, f p ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have hz : f p = 0 := by by_contra hh; exact hp (hfs hh)
    simp [hz]
  let E := ∫ p, energyDensity f p
  let M := ∫ p, f p ^ 2
  have hn : 0 ≤ E := integral_nonneg (fun p ↦ by unfold energyDensity; positivity)
  let k : ℝ := E / M + 1
  have hk0 : 0 ≤ E / M := div_nonneg hn hm.le
  have hk : 0 < k := by dsimp [k]; linarith
  refine ⟨k, hk, fun h ↦ ?_⟩
  have H := h f hf hc
  unfold quadraticForm at H
  rw [he] at H
  change 0 ≤ E + k ^ 2 * (M - 2 * M) at H
  have hKM : (E / M) * M = E := div_mul_cancel₀ E hm.ne'
  have hsq : E / M < k ^ 2 := by dsimp [k]; nlinarith [sq_nonneg (E / M)]
  have hh := mul_lt_mul_of_pos_right hsq hm
  rw [hKM] at hh
  linarith

end TransmissionProof

open TransmissionProof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_01466.main) := by
  intro H
  obtain ⟨k, hk, hn⟩ := disk_has_negative_form
  let h : ℝ := 1 / (8 * k)
  let L : ℝ := 5 / h
  have hh : 0 < h := by unfold h; positivity
  have hL : 0 < L := by unfold L; positivity
  have harea : 4 < L * h := by dsimp [L]; rw [div_mul_cancel₀ _ hh.ne']; norm_num
  have hstrip : ellipse L h ⊆ (univ : Set ℝ) ×ˢ Ioo (-h) h :=
    (ellipse_box hL hh).trans (prod_mono (subset_univ _) (Subset.rfl))
  have hb : 4 * h * k ≤ 1 := by dsimp [h]; field_simp; linarith
  exact hn (H _ _ (ellipse_region (by norm_num) (by norm_num)) (ellipse_region hL hh)
    (ellipse_area hh hL harea) k hk (strip_bound h hh hstrip k hk hb))
