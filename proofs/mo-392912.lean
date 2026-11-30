import OMAStatements.S_mo_392912
import Mathlib

open OMA.S_mo_392912

open MeasureTheory

instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

instance : MeasurableSpace Real.Angle :=
  inferInstanceAs (MeasurableSpace (AddCircle (2 * Real.pi)))

instance : BorelSpace Real.Angle :=
  inferInstanceAs (BorelSpace (AddCircle (2 * Real.pi)))

instance : CompactSpace Real.Angle :=
  inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))

instance : IsTopologicalAddGroup Real.Angle :=
  inferInstanceAs (IsTopologicalAddGroup (AddCircle (2 * Real.pi)))

noncomputable def angleLaw : Measure Real.Angle := @AddCircle.haarAddCircle (2 * Real.pi) _

instance : IsProbabilityMeasure angleLaw :=
  inferInstanceAs (IsProbabilityMeasure (@AddCircle.haarAddCircle (2 * Real.pi) _))

noncomputable def wave (x : ℝ) (t : Real.Angle) : ℝ := (t + (x : Real.Angle)).cos

lemma wave_cont (x : ℝ) : Continuous (wave x) :=
  Real.Angle.continuous_cos.comp (continuous_id.add continuous_const)

lemma wave_abs_le (x : ℝ) (t : Real.Angle) : |wave x t| ≤ 1 := by
  induction t using Real.Angle.induction_on with
  | _ t =>
    change |((t : Real.Angle) + (x : Real.Angle)).cos| ≤ 1
    rw [← Real.Angle.coe_add, Real.Angle.cos_coe]
    exact Real.abs_cos_le_one _

lemma wave_lip (x y : ℝ) (t : Real.Angle) : |wave x t - wave y t| ≤ |x - y| := by
  induction t using Real.Angle.induction_on with
  | _ t =>
    change |((t : Real.Angle) + (x : Real.Angle)).cos -
      ((t : Real.Angle) + (y : Real.Angle)).cos| ≤ |x - y|
    rw [← Real.Angle.coe_add, ← Real.Angle.coe_add, Real.Angle.cos_coe, Real.Angle.cos_coe]
    convert Real.abs_cos_sub_cos_le (t + x) (t + y) using 2; ring

lemma shift_preserves (x : ℝ) :
    MeasurePreserving (· + (x : Real.Angle)) angleLaw angleLaw := by
  unfold angleLaw
  exact measurePreserving_add_right AddCircle.haarAddCircle (x : Real.Angle)

lemma wave_law (x : ℝ) :
    Measure.map (wave x) angleLaw = Measure.map Real.Angle.cos angleLaw := by
  change Measure.map (Real.Angle.cos ∘ (· + (x : Real.Angle))) angleLaw = _
  rw [← Measure.map_map Real.Angle.continuous_cos.measurable (shift_preserves x).measurable,
    (shift_preserves x).map_eq]

lemma wave_sq_integrable (a b : ℝ) :
    Integrable (fun t => (wave a t - wave b t) ^ 2) angleLaw :=
  ((wave_cont a).sub (wave_cont b) |>.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma sin_sq_half : ∫ t : Real.Angle, t.sin ^ 2 ∂angleLaw = 1 / 2 := by
  change (∫ t : AddCircle (2 * Real.pi), Real.Angle.sin t ^ 2
    ∂AddCircle.haarAddCircle) = 1 / 2
  rw [AddCircle.integral_haarAddCircle]
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
    (fun t : AddCircle (2 * Real.pi) => Real.Angle.sin t ^ 2)]
  change (2 * Real.pi)⁻¹ • (∫ t in (0 : ℝ)..(0 + 2 * Real.pi),
    Real.sin t ^ 2) = 1 / 2
  simp [integral_sin_sq, Real.sin_two_pi, Real.cos_two_pi]
  field_simp [Real.pi_ne_zero]

lemma wave_sq (x y : ℝ) :
    (∫ t, (wave x t - wave y t) ^ 2 ∂angleLaw) =
      2 * Real.sin ((x - y) / 2) ^ 2 := by
  have h (t : Real.Angle) :
      (wave x t - wave y t) ^ 2 =
        4 * Real.sin ((x - y) / 2) ^ 2 *
          (t + (((x + y) / 2 : ℝ) : Real.Angle)).sin ^ 2 := by
    induction t using Real.Angle.induction_on with
    | _ t =>
      change (((t : Real.Angle) + (x : Real.Angle)).cos -
        ((t : Real.Angle) + (y : Real.Angle)).cos) ^ 2 = _
      simp only [← Real.Angle.coe_add, Real.Angle.cos_coe, Real.Angle.sin_coe]
      rw [Real.cos_sub_cos]
      rw [show (t + x - (t + y)) / 2 = (x - y) / 2 by ring,
        show (t + x + (t + y)) / 2 = t + (x + y) / 2 by ring]
      ring
  simp_rw [h]
  rw [integral_const_mul]
  let z : Real.Angle := ((x + y) / 2 : ℝ)
  have hm := (shift_preserves ((x + y) / 2)).integral_comp
    (f := (· + z)) ((MeasurableEquiv.addRight z).measurableEmbedding) (fun t : Real.Angle => t.sin ^ 2)
  rw [hm, sin_sq_half]
  ring

lemma wave_separation {a b : ℝ} (h : |a - b| ≤ 1) :
    ((a - b) / 4) ^ 2 ≤ ∫ t, (wave a t - wave b t) ^ 2 ∂angleLaw := by
  rw [wave_sq]
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  have hπ : Real.pi < 4 := Real.pi_lt_four
  have hπ' : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hh : |(a - b) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hs := Real.mul_abs_le_abs_sin hh
  have hl : |a - b| / 4 ≤ |Real.sin ((a - b) / 2)| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
    calc
      _ ≤ 2 / Real.pi * (|a - b| / 2) := by
        rw [show 2 / Real.pi * (|a - b| / 2) = |a - b| / Real.pi by ring]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hp hπ.le
      _ ≤ _ := hs
  have hsq := sq_le_sq.mpr (by simpa [abs_div] using hl :
    |(a - b) / 4| ≤ |Real.sin ((a - b) / 2)|)
  nlinarith [sq_nonneg (Real.sin ((a - b) / 2))]

lemma cost_sq (a b : ℝ) : (cost angleLaw 2 (wave a) (wave b)) ^ 2 =
    ∫ t, (wave a t - wave b t) ^ 2 ∂angleLaw := by
  simp only [cost, Real.rpow_two, sq_abs, one_div]
  have h : 0 ≤ ∫ t, (wave a t - wave b t) ^ 2 ∂angleLaw :=
    integral_nonneg fun _ => sq_nonneg _
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, Real.sq_sqrt h]

lemma cost_nonneg (a b : ℝ) : 0 ≤ cost angleLaw 2 (wave a) (wave b) := by
  apply Real.rpow_nonneg
  exact integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

lemma common_center {a b c ε : ℝ}
    (ha : cost angleLaw 2 (wave a) (wave c) ≤ ε)
    (hb : cost angleLaw 2 (wave b) (wave c) ≤ ε) :
    (∫ t, (wave a t - wave b t) ^ 2 ∂angleLaw) ≤ 4 * ε ^ 2 := by
  have hsq x (hx : cost angleLaw 2 (wave x) (wave c) ≤ ε) :
      (∫ t, (wave x t - wave c t) ^ 2 ∂angleLaw) ≤ ε ^ 2 := by
    rw [← cost_sq]
    exact pow_le_pow_left₀ (cost_nonneg x c) hx 2
  calc
    _ ≤ ∫ t, (2 * (wave a t - wave c t)^2 + 2 * (wave b t - wave c t)^2) ∂angleLaw := by
      apply integral_mono (wave_sq_integrable a b)
        (((wave_sq_integrable a c).const_mul 2).add ((wave_sq_integrable b c).const_mul 2))
      intro t
      change (wave a t - wave b t)^2 ≤ 2 * (wave a t - wave c t)^2 +
        2 * (wave b t - wave c t)^2
      nlinarith [sq_nonneg (wave a t + wave b t - 2 * wave c t)]
    _ ≤ _ := by
      rw [integral_add ((wave_sq_integrable a c).const_mul 2)
        ((wave_sq_integrable b c).const_mul 2), integral_const_mul, integral_const_mul]
      linarith [hsq a ha, hsq b hb]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392912.main) := by
  intro h
  let e' : Parameter 1 ≃ₗᵢ[ℝ] ℝ :=
    { (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ) with
      norm_map' := by
        intro x
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
        rfl }
  let e := e'.symm
  let f : Parameter 1 → Real.Angle → ℝ := fun x => wave (e.symm x)
  obtain ⟨C, hC, cover⟩ := h 1 2 2 (by norm_num) (by norm_num) Real.Angle angleLaw f
    (fun _ => (wave_cont _).measurable)
    (fun x y => (wave_law _).trans (wave_law _).symm)
    ⟨1, fun _ _ => wave_abs_le _ _⟩ (by
      intro δ hδ
      calc
        _ ≤ ∫⁻ _ : Real.Angle, ENNReal.ofReal (δ ^ (2 : ℝ)) ∂angleLaw := ?_
        _ = _ := by simp
      apply lintegral_mono
      intro t
      apply ENNReal.ofReal_le_ofReal
      apply csSup_le
      · exact ⟨0, 0, 0, by simpa using hδ.le, by simp⟩
      · rintro a ⟨x, y, hxy, rfl⟩
        have hd : |e.symm x - e.symm y| ≤ δ := by
          simpa only [← Real.norm_eq_abs, ← map_sub, LinearIsometryEquiv.norm_map] using hxy
        simp only [Real.rpow_two]
        exact pow_le_pow_left₀ (abs_nonneg _) ((wave_lip _ _ _).trans hd) 2)
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * C ^ 2 + 1)
  let N : ℝ := n
  have hN : 1 < N := by dsimp [N]; nlinarith [sq_nonneg C]
  let ε : ℝ := 1 / (16 * N)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : ε ≤ 1 := by
    dsimp [ε]
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨centers, hc, hbound⟩ := cover ε hε hε'
  have hpoint (i : Fin n) : ∃ y : centers, cost angleLaw 2
      (wave ((i : ℕ) / N)) (wave (e.symm y.val)) ≤ ε := by
    obtain ⟨y, hy, hd⟩ := hc (e ((i : ℕ) / N))
    refine ⟨⟨y, hy⟩, ?_⟩
    simpa [f] using hd
  classical
  choose select hselect using hpoint
  have hsel : Function.Injective select := by
    intro i j hij
    by_contra hne
    have hij' : (i : ℕ) ≠ (j : ℕ) := fun hh => hne (Fin.ext hh)
    have hdiff : 1 ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hij' with hh | hh
      · rw [abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast hh.le))]
        have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hh)
        linarith
      · rw [abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast hh.le))]
        have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hh)
        linarith
    have hsmall (k : Fin n) : 0 ≤ ((k : ℕ) : ℝ) / N ∧ ((k : ℕ) : ℝ) / N ≤ 1 := by
      constructor
      · positivity
      · exact (div_le_one (by positivity)).mpr (by dsimp [N]; exact_mod_cast k.isLt.le)
    have hdist : |((i : ℕ) : ℝ) / N - ((j : ℕ) : ℝ) / N| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hsmall i).1, (hsmall j).2],
        by linarith [(hsmall i).2, (hsmall j).1]⟩
    have hlo : 1 / N ≤ |((i : ℕ) : ℝ) / N - ((j : ℕ) : ℝ) / N| := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < N)]
      gcongr
    have hlo' : (1 / (4 * N)) ^ 2 ≤
        ((((i : ℕ) : ℝ) / N - ((j : ℕ) : ℝ) / N) / 4) ^ 2 := by
      apply sq_le_sq.mpr
      rw [abs_of_pos (by positivity : 0 < 1 / (4 * N)), abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      convert div_le_div_of_nonneg_right hlo (by norm_num : (0 : ℝ) ≤ 4) using 1
      ring
    have hupper := common_center (hselect i) (by simpa only [hij] using hselect j)
    have hx := hlo'.trans ((wave_separation hdist).trans hupper)
    have heq : 1 / (4 * N) = 4 * ε := by dsimp [ε]; ring
    rw [heq] at hx
    nlinarith [sq_pos_of_pos hε]
  have hcard : N ≤ (centers.card : ℝ) := by
    have hk := Fintype.card_le_of_injective select hsel
    simpa [N] using (show (n : ℝ) ≤ (centers.card : ℝ) by exact_mod_cast (by simpa using hk : n ≤ centers.card))
  norm_num at hbound
  rw [← Real.sqrt_eq_rpow] at hbound
  have he : 1 / ε = 16 * N := by dsimp [ε]; field_simp
  rw [one_div] at he
  rw [he] at hbound
  have hp : 0 ≤ C * Real.sqrt (16 * N) := by positivity
  have hk := pow_le_pow_left₀ (show 0 ≤ N by positivity) (hcard.trans hbound) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hk
  have : N ≤ 16 * C ^ 2 := by
    apply le_of_not_gt
    intro H
    nlinarith [mul_pos (sub_pos.mpr H) (show 0 < N from by positivity)]
  dsimp [N] at this
  linarith
