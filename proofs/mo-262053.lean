import OMAStatements.S_mo_262053

open OMA.S_mo_262053 MeasureTheory
open scoped BigOperators ENNReal

private theorem power_expand (g : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' k, g k) ^ m = ∑' k : Fin m → ℕ, ∏ j, g (k j) := by
  induction m with
  | zero =>
    rw [pow_zero, tsum_eq_single (fun i => Fin.elim0 i)]
    · simp
    · intro k hk
      exact (hk (Subsingleton.elim _ _)).elim
  | succ m ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv fun _ : Fin (m + 1) => ℕ).tsum_eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]

theorem OMA.solution : type_of% @OMA.S_mo_262053.main := by
  intro n m hn
  classical
  let s : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Ioo 0 1
  have hs : MeasurableSet s := MeasurableSet.pi (Set.to_countable _) fun _ _ =>
    measurableSet_Ioo
  let u (x : Fin n → ℝ) : ℝ := ∏ i, x i
  let c (k : Fin m → ℕ) : ℝ := ∏ j, 1 / ((k j : ℝ) + 1)
  let d (k : Fin m → ℕ) : ℕ := ∑ j, k j
  let term (k : Fin m → ℕ) (x : Fin n → ℝ) : ℝ := c k * u x ^ d k
  have hc (k : Fin m → ℕ) : 0 ≤ c k := by positivity
  have hterm (k : Fin m → ℕ) : Measurable (term k) := by
    unfold term u
    fun_prop
  have hcoord {x : Fin n → ℝ} (hx : x ∈ s) (i : Fin n) :
      x i ∈ Set.Ioo (0 : ℝ) 1 := hx i (Set.mem_univ _)
  have hu {x : Fin n → ℝ} (hx : x ∈ s) : u x ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨Finset.prod_pos fun i _ => (hcoord hx i).1, ?_⟩
    let i : Fin n := ⟨0, hn⟩
    unfold u
    rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right (hcoord hx i).1.le
      (Finset.prod_le_one (fun j _ => (hcoord hx j).1.le)
        (fun j _ => (hcoord hx j).2.le))).trans_lt (hcoord hx i).2
  unfold K
  change (∫⁻ x in s, ENNReal.ofReal ((-Real.log (1 - u x) / u x) ^ m)) = _
  have pointwise (x : Fin n → ℝ) (hx : x ∈ s) :
      ENNReal.ofReal ((-Real.log (1 - u x) / u x) ^ m) =
        ∑' k : Fin m → ℕ, ENNReal.ofReal (term k x) := by
    obtain ⟨hp, hl⟩ := hu hx
    let g (k : ℕ) := u x ^ k / ((k : ℝ) + 1)
    have hg (k : ℕ) : 0 ≤ g k := by positivity
    have series : HasSum g (-Real.log (1 - u x) / u x) := by
      have h := (Real.hasSum_pow_div_log_of_abs_lt_one
        (show |u x| < 1 by rwa [abs_of_pos hp])).div_const (u x)
      have hg_eq (k : ℕ) : u x ^ (k + 1) / ((k : ℝ) + 1) / u x = g k := by
        dsimp [g]
        rw [pow_succ]
        field_simp
      simpa only [hg_eq] using h
    have hnonneg : 0 ≤ -Real.log (1 - u x) / u x := by
      rw [← series.tsum_eq]
      exact tsum_nonneg hg
    rw [ENNReal.ofReal_pow hnonneg, ← series.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg hg series.summable, power_expand]
    congr 1
    funext k
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => hg (k j))]
    congr 1
    simp only [g, term, c, d, div_eq_mul_inv, one_mul, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, mul_comm]
  rw [lintegral_congr_ae ((ae_restrict_iff' hs).mpr
    (Filter.Eventually.of_forall pointwise))]
  rw [lintegral_tsum fun k => (hterm k).ennreal_ofReal.aemeasurable]
  congr 1
  funext k
  let μ : Fin n → Measure ℝ := fun _ => volume.restrict (Set.Ioo 0 1)
  have hμ : volume.restrict s = Measure.pi μ := by
    exact Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ)) _
  have hpows : ∀ i : Fin n, Integrable (fun t : ℝ => t ^ d k) (μ i) := by
    intro i
    have h : Integrable (fun t : ℝ => t ^ d k) (volume.restrict (Set.Ioc 0 1)) := by
      exact ((continuous_id.pow (d k)).intervalIntegrable (μ := volume) 0 1).1
    exact h.mono_measure (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl)
  have fun_eq (x : Fin n → ℝ) : term k x = c k * ∏ i, x i ^ d k := by
    simp [term, u, Finset.prod_pow]
  have hi : Integrable (term k) (volume.restrict s) := by
    rw [hμ]
    exact ((Integrable.fintype_prod hpows).const_mul (c k)).congr
      (Filter.Eventually.of_forall fun x => (fun_eq x).symm)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' hs).mpr (Filter.Eventually.of_forall fun x hx =>
      mul_nonneg (hc k) (pow_nonneg (hu hx).1.le _)))]
  rw [hμ]
  simp_rw [fun_eq]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun (_ : Fin n) (t : ℝ) => t ^ d k)]
  have hone (i : Fin n) : ∫ t : ℝ, t ^ d k ∂μ i = 1 / ((d k : ℝ) + 1) := by
    change (∫ t in Set.Ioo 0 1, t ^ d k) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp
  simp_rw [hone]
  simp [c, d, div_eq_mul_inv, Finset.prod_inv_distrib]
