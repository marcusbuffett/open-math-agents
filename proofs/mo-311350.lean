import OMAStatements.S_mo_311350

open OMA.S_mo_311350
open MeasureTheory
open scoped ENNReal

private theorem grid (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : |x| ≤ 1) :
    ∃ q : Fin (2 * m + 1), |x - ((q.val : ℝ) / m - 1)| ≤ 1 / m ∧
      |(q.val : ℝ) / m - 1| ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx' := abs_le.mp hx
  let y := (x + 1) * m
  have hy0 : 0 ≤ y := mul_nonneg (by linarith) hm'.le
  have hym : y ≤ (2 * m : ℕ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hm'.le
  let q : Fin (2 * m + 1) := ⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hym)⟩
  have hqlo : (q.val : ℝ) ≤ y := Nat.floor_le hy0
  have hqhi : y < (q.val : ℝ) + 1 := Nat.lt_floor_add_one y
  refine ⟨q, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hq := (div_le_iff₀ hm').mpr hqlo
    have hn : 0 ≤ (1 : ℝ) / m := by positivity
    linarith
  · have hq : x + 1 - (q.val : ℝ) / m ≤ 1 / m := by
      have hh : (x + 1) * m ≤ (q.val : ℝ) + 1 := hqhi.le
      have hp := (le_div_iff₀ hm').mpr hh
      rw [add_div] at hp
      linarith
    linarith
  · have : 0 ≤ (q.val : ℝ) / m := by positivity
    linarith
  · have : (q.val : ℝ) / m ≤ 2 := (div_le_iff₀ hm').mpr (hqlo.trans (by
      simpa using hym))
    linarith

private abbrev Parameters (n m : ℕ) (j : Fin n) :=
  Option (Fin n) → {k : Fin n // k ≠ j} → Fin (2 * m + 1)

private noncomputable def center (n m : ℕ) (j : Fin n) (q : Parameters n m j) (i k : Fin n) : ℝ :=
  let val (r : Option (Fin n)) (a : {a : Fin n // a ≠ j}) := (q r a : ℕ) / (m : ℝ) - 1
  if h : k = j then -∑ a, val (some i) a * val none a else val (some i) ⟨k, h⟩

private theorem near_center (n m : ℕ) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin n) ℝ) (hs : A.det = 0)
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (j : Fin n) (q : Parameters n m j), ∀ i k, |A i k - center n m j q i k| ≤ (2 * n + 1) / m := by
  classical
  obtain ⟨v, hv, hAv⟩ := A.exists_mulVec_eq_zero_iff.mpr hs
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! hc
    exact hv (funext hc)
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i => |v i|) ⟨k, Finset.mem_univ _⟩
  have hj' (a : Fin n) : |v a| ≤ |v j| := hj _ (Finset.mem_univ _)
  have hj0 : v j ≠ 0 := abs_pos.mp ((abs_pos.mpr hk).trans_le (hj' k))
  let w (a : Fin n) := v a / v j
  have hw (a : Fin n) : |w a| ≤ 1 := by
    rw [show w a = v a / v j from rfl, abs_div, div_le_iff₀ (abs_pos.mpr hj0), one_mul]
    exact hj' a
  have hrow (i : Fin n) : A i j = -∑ a : {k : Fin n // k ≠ j}, A i a * w a := by
    have hs' : (∑ a, A i a * w a) = 0 := by
      have h := congrFun hAv i
      change (∑ a, A i a * v a) = 0 at h
      calc
        (∑ a, A i a * w a) = (∑ a, A i a * v a) / v j := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
        _ = 0 := by rw [h, zero_div]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), show w j = 1 from div_self hj0,
      mul_one] at hs'
    rw [← Finset.sum_subtype (Finset.univ.erase j) (by simp) (fun a => A i a * w a)]
    linarith
  let param (r : Option (Fin n)) (a : {k : Fin n // k ≠ j}) :=
    r.elim (w a) (fun i => A i a)
  have hp (r) (a) : |param r a| ≤ 1 := by
    cases r with
    | none => exact hw a
    | some i =>
      change |A i a| ≤ 1
      rw [abs_of_nonneg (hA i a).1]
      exact (hA i a).2
  choose q hdiff hval using fun r a => grid m hm (param r a) (hp r a)
  let val (r : Option (Fin n)) (a : {k : Fin n // k ≠ j}) := (q r a : ℕ) / (m : ℝ) - 1
  have habs (i : Fin n) (a : {k : Fin n // k ≠ j}) :
      |A i a * w a - val (some i) a * val none a| ≤ 2 / m := by
    calc
      _ = |(A i a - val (some i) a) * w a +
            val (some i) a * (w a - val none a)| := by ring_nf
      _ ≤ |A i a - val (some i) a| * |w a| +
            |val (some i) a| * |w a - val none a| := by
        simpa only [abs_mul] using abs_add_le
          ((A i a - val (some i) a) * w a) (val (some i) a * (w a - val none a))
      _ ≤ (1 / m) * 1 + 1 * (1 / m) :=
        add_le_add (mul_le_mul (hdiff (some i) a) (hw a) (abs_nonneg _) (by positivity))
          (mul_le_mul (hval (some i) a) (hdiff none a) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨j, q, fun i k => ?_⟩
  by_cases h : k = j
  · subst k
    simp only [center, dif_pos]
    change |A i j - -∑ a, val (some i) a * val none a| ≤ _
    rw [hrow, neg_sub_neg, abs_sub_comm, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a : {k : Fin n // k ≠ j}, |A i a * w a - val (some i) a * val none a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : {k : Fin n // k ≠ j}, 2 / (m : ℝ) := Finset.sum_le_sum fun a _ => habs i a
      _ ≤ _ := by
        simp [Fintype.card_subtype_compl]
        have hn : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right hm']
        linarith
  · simp only [center, dif_neg h]
    exact (hdiff (some i) ⟨k, h⟩).trans
      ((div_le_div_iff_of_pos_right hm').mpr (by
        have hn : (0 : ℝ) ≤ n := by positivity
        linarith))

theorem OMA.solution : type_of% @OMA.S_mo_311350.main := by
  intro n m hm ε hε
  classical
  let R : ℝ := ε + (2 * n + 1) / m
  let box (p : Σ j : Fin n, Parameters n m j) : Set (Fin n → Fin n → ℝ) :=
    Set.univ.pi fun i => Set.univ.pi fun k =>
      Set.Icc (center n m p.1 p.2 i k - R) (center n m p.1 p.2 i k + R)
  have hvol (p) : volume (box p) = ENNReal.ofReal (2 * R) ^ (n * n) := by
    simp only [box, volume_pi_pi, Real.volume_Icc, add_sub_sub_cancel, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [← two_mul R]
  have hcover : neighborhood n ε ⊆ ⋃ p, box p := by
    rintro B ⟨A, hsing, hcube, hdist⟩
    obtain ⟨j, q, hq⟩ := near_center n m hm A hsing hcube
    refine Set.mem_iUnion.mpr ⟨⟨j, q⟩, fun i _ k _ => ?_⟩
    have hentry : |B i k - A i k| < ε := by
      refine lt_of_le_of_lt ?_ hdist
      simpa only [Real.dist_eq] using
        (PiLp.dist_apply_le
          (WithLp.toLp 2 fun p : Fin n × Fin n => B p.1 p.2)
          (WithLp.toLp 2 fun p : Fin n × Fin n => A p.1 p.2) (i, k))
    have htotal : |B i k - center n m j q i k| ≤ R := by
      rw [show B i k - center n m j q i k = (B i k - A i k) +
        (A i k - center n m j q i k) by ring]
      exact (abs_add_le ..).trans (add_le_add hentry.le (hq i k))
    have h := abs_le.mp htotal
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine (measure_mono hcover).trans ((measure_iUnion_le box).trans ?_)
  have hcard : Fintype.card (Σ j : Fin n, Parameters n m j) =
      n * (2 * m + 1) ^ (n * n - 1) := by
    have hexp : (n - 1) * (n + 1) = n * n - 1 := by
      cases n <;> simp [Nat.succ_mul, Nat.mul_succ]
    simp [Fintype.card_sigma, Fintype.card_subtype_compl, ← pow_mul, hexp]
  simp [hvol, tsum_fintype, hcard, R, nsmul_eq_mul, mul_assoc]
