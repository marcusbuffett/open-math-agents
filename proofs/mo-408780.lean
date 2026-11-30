import OMAStatements.S_mo_408780

open OMA.S_mo_408780 MeasureTheory Set Metric
open scoped ContDiff

private theorem integral_triangle {f g h : ℝ → ℝ}
    (hf : IntegrableOn f domain) (hg : IntegrableOn g domain) (hh : IntegrableOn h domain) :
    (∫ x in domain, |f x - h x|) ≤
      (∫ x in domain, |f x - g x|) + ∫ x in domain, |h x - g x| := by
  change (∫ x in domain, |(f - h) x|) ≤
    (∫ x in domain, |(f - g) x|) + ∫ x in domain, |(h - g) x|
  rw [← integral_add (hf.sub hg).abs (hh.sub hg).abs]
  exact integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hh.sub hg).abs) fun x => by
    simpa [abs_sub_comm (g x) (h x)] using abs_sub_le (f x) (g x) (h x)

private theorem triangle {u v w : Data}
    (hu : IntegrableData u) (hv : IntegrableData v) (hw : IntegrableData w) :
    distData u w ≤ distData u v + distData w v := by
  unfold distData normData
  have h1 := integral_triangle hu.1 hv.1 hw.1
  have h2 := integral_triangle hu.2 hv.2 hw.2
  dsimp at *
  linarith only [h1, h2]

private theorem int_smooth {f : ℝ → ℝ} (h : Continuous f) : IntegrableOn f domain :=
  (h.continuousOn.integrableOn_compact (K := Icc 0 1) isCompact_Icc).mono_set Ioo_subset_Icc_self

private theorem scale (a : ℝ) (ha : 0 ≤ a) (u : Data) :
    normData (fun x => a * u.1 x, fun x => a * u.2 x) = a * normData u := by
  simp only [normData, abs_mul, abs_of_nonneg ha, integral_const_mul, mul_add]

private theorem separation {u v : Data} (hu : IntegrableData u) (hv : IntegrableData v)
    (hd : ∀ x, (u.1 x = 0 ∧ u.2 x = 0) ∨ (v.1 x = 0 ∧ v.2 x = 0)) :
    distData u v = normData u + normData v := by
  have h1 (x : ℝ) : |u.1 x - v.1 x| = |u.1 x| + |v.1 x| := by
    rcases hd x with h | h <;> simp [h.1]
  have h2 (x : ℝ) : |u.2 x - v.2 x| = |u.2 x| + |v.2 x| := by
    rcases hd x with h | h <;> simp [h.2]
  change (∫ x in domain, |u.1 x - v.1 x|) + (∫ x in domain, |u.2 x - v.2 x|) = _
  simp only [h1, h2, integral_add hu.1.abs hv.1.abs, integral_add hu.2.abs hv.2.abs, normData]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_408780.main := by
  intro M ε hM hε he k centers hc
  classical
  let u : ℝ := (M + 2 * ε) / 2
  have hu : ε < u ∧ u < M := by dsimp [u]; constructor <;> linarith
  let δ : ℝ := 1 / ((k : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  let a (i : Fin (k + 1)) : ℝ := (i.val + 1) * δ
  let B (i : Fin (k + 1)) : ContDiffBump (a i) :=
    ⟨δ / 6, δ / 3, by positivity, by linarith⟩
  let F (i : Fin (k + 1)) : ℝ → ℝ := B i
  have hF (i) : ContDiff ℝ ∞ (F i) := (B i).contDiff
  have ha (i : Fin (k + 1)) : δ ≤ a i ∧ a i ≤ 1 - δ := by
    have hi : (i.val : ℝ) ≤ k := by exact_mod_cast (show i.val ≤ k by omega)
    have hs : ((k : ℝ) + 2) * δ = 1 := by dsimp [δ]; field_simp
    dsimp [a]
    constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
    · nlinarith [mul_le_mul_of_nonneg_right hi hδ.le]
  have hsupport (i) : tsupport (F i) ⊆ domain := by
    rw [(B i).tsupport_eq]
    intro x hx
    have hd := abs_le.mp (show |x - a i| ≤ δ / 3 by simpa [B, Real.dist_eq] using hx)
    exact ⟨by linarith [(ha i).1], by linarith [(ha i).2]⟩
  let D (i : Fin (k + 1)) : Data := (F i, deriv (F i))
  have hb (i) : 0 < normData (D i) := by
    have hpos : 0 < ∫ x : ℝ, |F i x| :=
      (hF i).continuous.abs.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (B i).hasCompactSupport.abs (fun _ => abs_nonneg _) (x := a i) (by
          change |B i (a i)| ≠ 0
          rw [(B i).one_of_mem_closedBall (mem_closedBall_self (B i).rIn_pos.le)]
          norm_num)
    have hi : (∫ x in domain, |F i x|) = ∫ x : ℝ, |F i x| := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport (fun hh => hx (hsupport i hh))]
    have hd : 0 ≤ ∫ x in domain, |deriv (F i) x| := integral_nonneg fun _ => abs_nonneg _
    change 0 < (∫ x in domain, |F i x|) + _
    rw [hi]
    linarith
  let c (i : Fin (k + 1)) : ℝ := u / normData (D i)
  have hpos (i) : 0 < c i := div_pos (lt_trans hε hu.1) (hb i)
  let f (i : Fin (k + 1)) (x : ℝ) := c i * F i x
  have hs (i) : ContDiff ℝ ∞ (f i) := contDiff_const.mul (hF i)
  have hfs (i) : tsupport (f i) ⊆ tsupport (F i) :=
    closure_mono (fun x hx h => hx (by simp [f, h]))
  have hd (i) : deriv (f i) = fun x => c i * deriv (F i) x := by
    funext x
    exact (((hF i).differentiable (by simp) x).hasDerivAt.const_mul _).deriv
  let U (i : Fin (k + 1)) : Data := (f i, deriv (f i))
  have hU (i) : IntegrableData (U i) :=
    ⟨int_smooth (hs i).continuous, int_smooth ((hs i).continuous_deriv (by simp))⟩
  have hn (i) : normData (U i) = u := by
    change normData (f i, deriv (f i)) = u
    rw [hd]
    change normData (fun x => c i * (D i).1 x, fun x => c i * (D i).2 x) = u
    rw [scale _ (hpos i).le]
    exact div_mul_cancel₀ _ (hb i).ne'
  have hdist (i j : Fin (k + 1)) (hij : i ≠ j) : distData (U i) (U j) = 2 * u := by
    have hsep : δ ≤ |a i - a j| := by
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
      · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_right hh hδ.le])]
        dsimp [a]
        nlinarith [mul_le_mul_of_nonneg_right hh hδ.le]
      · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
        rw [abs_of_nonneg (by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_right hh hδ.le])]
        dsimp [a]
        nlinarith [mul_le_mul_of_nonneg_right hh hδ.le]
    have hdis (x : ℝ) : x ∉ tsupport (f i) ∨ x ∉ tsupport (f j) := by
      by_contra! h
      have hi := hfs i h.1
      have hj := hfs j h.2
      rw [(B i).tsupport_eq] at hi
      rw [(B j).tsupport_eq] at hj
      have hei : |x - a i| ≤ δ / 3 := by simpa [B, Real.dist_eq] using hi
      have hej : |x - a j| ≤ δ / 3 := by simpa [B, Real.dist_eq] using hj
      have ht := abs_sub_le (a i) x (a j)
      rw [abs_sub_comm (a i) x] at ht
      linarith
    rw [separation (hU i) (hU j) (fun x => (hdis x).elim
      (fun h => Or.inl ⟨image_eq_zero_of_notMem_tsupport h, deriv_of_notMem_tsupport h⟩)
      (fun h => Or.inr ⟨image_eq_zero_of_notMem_tsupport h, deriv_of_notMem_tsupport h⟩)),
      hn, hn]
    ring
  by_contra! h
  have hncover (i : Fin (k + 1)) : ∃ j, distData (U i) (centers j) ≤ ε :=
    h _ (hs i) ((hfs i).trans (hsupport i)) ((hn i).trans_lt hu.2)
  choose m hm using hncover
  have hinj : Function.Injective m := by
    intro i j heq
    by_contra hij
    have ht := triangle (hU i) (hc (m i)) (hU j)
    rw [hdist i j hij, heq] at ht
    have hi := hm i
    rw [heq] at hi
    linarith only [ht, hi, hm j, hu.1]
  have hh := Fintype.card_le_of_injective m hinj
  simp at hh
