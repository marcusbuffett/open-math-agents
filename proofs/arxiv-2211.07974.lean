import OMAStatements.S_arxiv_2211_07974

open MeasureTheory Set ENNReal Metric
open scoped ENNReal NNReal
open OMA.S_arxiv_2211_07974

namespace MorreyProof

private abbrev E := ENNReal.ofReal

private def intervals : Set (Set ℝ) :=
  {s | ∃ a b : ℝ, a < b ∧ s = Icc a b}

private def center (n : ℕ) : ℝ := (n : ℝ)^2

private def centers : Set ℝ := range center

private noncomputable def w (x : ℝ) : ℝ≥0∞ :=
  E (min 1 ((4 * infDist x centers) ^ (7 / 6 : ℝ)))

private theorem intervals_Icc {a b : ℝ} (h : a < b) :
    Icc a b ∈ intervals := ⟨a, b, h, rfl⟩

private theorem center_gap {m n : ℕ} (h : m < n) : 1 ≤ center n - center m := by
  have h' : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
  simp only [center]
  nlinarith [sq_nonneg ((n : ℝ) - m - 1), mul_nonneg (show (0 : ℝ) ≤ m by positivity)
    (show 0 ≤ (n : ℝ) - m - 1 by linarith)]

private theorem centers_nonempty : centers.Nonempty := ⟨center 0, 0, rfl⟩

private theorem centers_closed : IsClosed centers := by
  refine isClosed_of_closure_subset ?_
  intro x hx
  have hn : ∀ ε > 0, ∃ i : ℕ, dist x (center i) < ε := by
    intro ε hε
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hn (1/3) (by norm_num)
  have hsmall : ∀ ε > 0, dist x (center i) < ε := by
    intro ε hε
    obtain ⟨j, hj⟩ := hn (min ε (1/3)) (lt_min hε (by norm_num))
    have he : i = j := by
      by_contra hij
      have hg : 1 ≤ dist (center i) (center j) := by
        rw [Real.dist_eq]
        rcases lt_or_gt_of_ne hij with h | h
        · exact (center_gap h).trans ((by simpa only [neg_sub] using neg_le_abs (center i - center j)))
        · exact (center_gap h).trans (le_abs_self _)
      have ht := dist_triangle (center i) x (center j)
      rw [dist_comm (center i) x] at ht
      have hj' := hj.trans_le (min_le_right _ _)
      linarith
    simpa [← he] using hj.trans_le (min_le_left _ _)
  have hz : dist x (center i) = 0 := by
    by_contra hne
    exact (lt_irrefl _) (hsmall _ (lt_of_le_of_ne dist_nonneg (fun he => hne he.symm)))
  exact ⟨i, (dist_eq_zero.mp hz).symm⟩

private theorem nearest (x : ℝ) : ∃ n : ℕ, infDist x centers = |x - center n| := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := centers_closed.exists_infDist_eq_dist centers_nonempty x
  exact ⟨n, hn.trans (Real.dist_eq _ _)⟩

private theorem infDist_near {x : ℝ} {n : ℕ} (h : |x - center n| ≤ 1/4) :
    infDist x centers = |x - center n| := by
  obtain ⟨m, hm⟩ := nearest x
  have hn := infDist_le_dist_of_mem (s := centers) (x := x) (y := center n) ⟨n, rfl⟩
  rw [Real.dist_eq, hm] at hn
  have he : m = n := by
    by_contra hne
    have hg : 1 ≤ dist (center m) (center n) := by
      rw [Real.dist_eq]
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact (center_gap h').trans ((by simpa only [neg_sub] using neg_le_abs (center m - center n)))
      · exact (center_gap h').trans (le_abs_self _)
    have ht := dist_triangle (center m) x (center n)
    rw [dist_comm (center m) x, Real.dist_eq x, Real.dist_eq x] at ht
    linarith
  simpa [he] using hm

private theorem w_measurable : Measurable w := by
  unfold w
  exact (measurable_const.min ((measurable_const.mul
    (Metric.lipschitz_infDist_pt (s := centers)).continuous.measurable).pow_const _)).ennreal_ofReal

private theorem w_le_one (x : ℝ) : w x ≤ 1 := by
  unfold w
  exact ENNReal.ofReal_le_one.mpr (min_le_left _ _)

private theorem w_near {x : ℝ} {n : ℕ} (h : |x - center n| ≤ 1/4) :
    w x = (E (4 * |x - center n|)) ^ (7/6 : ℝ) := by
  unfold w
  rw [infDist_near h, min_eq_right, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  exact Real.rpow_le_one (by positivity) (by linarith) (by norm_num)

private theorem w_away {x : ℝ} (h : ∀ n : ℕ, 1/4 ≤ |x - center n|) : w x = 1 := by
  obtain ⟨n, hn⟩ := nearest x
  unfold w
  rw [hn, min_eq_left (Real.one_le_rpow (by linarith [h n]) (by norm_num))]
  exact ENNReal.ofReal_one


private noncomputable abbrev μ : Measure ℝ := volume
private abbrev p : ℝ := 2
private noncomputable abbrev lam : ℝ := 1/3
private noncomputable abbrev θ : ℝ := 2/3
private noncomputable abbrev β : ℝ := 1/12

private theorem volume_bound {S : Set ℝ} {a b : ℝ} (h : S ⊆ Icc a b) :
    μ S ≤ E (b - a) := by
  exact (measure_mono h).trans_eq Real.volume_Icc

private theorem rpow_E_add {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    (E t) ^ (u + v) = (E t) ^ u * (E t) ^ v :=
  ENNReal.rpow_add _ _ (by simp [E, ht]) ENNReal.ofReal_ne_top

private theorem fMass {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hB : energyBound μ intervals p lam w f 1)
    {S : Set ℝ} {a b : ℝ} (h : a < b) (hS : MeasurableSet S) (hSI : S ⊆ Icc a b)
    {v : ℝ≥0∞} (hv : v ≠ 0) (hv' : v ≠ ∞) (hw : ∀ x ∈ S, v ≤ w x) :
    (∫⁻ x in S, f x ∂μ) ≤ (E (b - a)) ^ θ * v ^ (-(1/2) : ℝ) := by
  let t := E (b - a)
  have ht : 0 < b - a := sub_pos.mpr h
  have hweight : (∫⁻ x in S, (f x) ^ p ∂μ) ≤ t ^ lam / v := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hv) (Or.inl hv')).2
    rw [← lintegral_mul_const' _ _ hv']
    refine (setLIntegral_mono' (g := fun x => (f x)^p * w x) hS fun x hx => by gcongr; exact hw x hx).trans ?_
    refine (lintegral_mono_set hSI).trans ?_
    simpa only [one_mul, Real.volume_Icc] using hB (Icc a b) (intervals_Icc h)
  have hcs : (∫⁻ x in S, f x ∂μ) ≤
      (∫⁻ x in S, (f x) ^ p ∂μ) ^ (1/2 : ℝ) * μ S ^ (1/2 : ℝ) := by
    simpa only [Pi.mul_apply, Pi.one_apply, mul_one, one_mul, one_rpow, lintegral_const,
      Measure.restrict_apply_univ] using ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S)
        (show p.HolderConjugate p from Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
        hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  refine hcs.trans ((mul_le_mul' (rpow_le_rpow hweight (by norm_num))
    (rpow_le_rpow (volume_bound hSI) (by norm_num))).trans_eq ?_)
  change (t ^ lam / v) ^ (1/2 : ℝ) * t ^ (1/2 : ℝ) = t ^ θ * v ^ (-(1/2) : ℝ)
  rw [div_rpow_of_nonneg _ _ (by norm_num), ← rpow_mul, div_eq_mul_inv, rpow_neg]
  rw [mul_right_comm, ← rpow_E_add ht]
  congr 2
  norm_num [lam, θ]

/-- Dyadic shells around a zero of the weight. The local L¹ bounds are summable. -/
private noncomputable def annulus (c r : ℝ) (j : ℕ) : Set ℝ :=
  {x | r * (1/2 : ℝ) ^ (j+1) ≤ |x-c| ∧ |x-c| ≤ r * (1/2 : ℝ) ^ j}

private theorem annulus_meas (c r : ℝ) (j : ℕ) : MeasurableSet (annulus c r j) :=
  (isClosed_le continuous_const (continuous_id.sub continuous_const).abs).measurableSet.inter
    ((isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet)

private theorem pow_half_le_one (j : ℕ) : (1/2 : ℝ) ^ j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem annuli_cover {c r : ℝ} (hr : 0 < r) :
    Icc (c-r) (c+r) ⊆ {c} ∪ ⋃ j, annulus c r j := by
  intro x hx
  by_cases hxc : x = c
  · exact Or.inl hxc
  have hd : 0 < |x-c| := abs_pos.mpr (sub_ne_zero.mpr hxc)
  have hx' : |x-c| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hex : ∃ j : ℕ, r * (1/2 : ℝ) ^ j < |x-c| := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hd hr) (by norm_num : (1/2 : ℝ) < 1)
    exact ⟨j, by have := (lt_div_iff₀ hr).1 hj; simpa only [mul_comm] using this⟩
  let k := Nat.find hex
  have hk : r * (1/2 : ℝ)^k < |x-c| := Nat.find_spec hex
  have hne : k ≠ 0 := by
    intro he
    rw [he, pow_zero, mul_one] at hk
    exact (not_lt_of_ge hx') hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine Or.inr (mem_iUnion.mpr ⟨j, ?_⟩)
  refine ⟨by simpa only [hj] using hk.le, ?_⟩
  by_contra h
  have hle := Nat.find_min' hex (lt_of_not_ge h)
  omega

private noncomputable def holeConst : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ β * (1 - (2⁻¹ : ℝ≥0∞) ^ β)⁻¹

private theorem holeConst_finite : holeConst ≠ ∞ := by
  have ha : (2⁻¹ : ℝ≥0∞) < 1 := by norm_num
  have hpow : (2⁻¹ : ℝ≥0∞) ^ β < 1 := by
    simpa using ENNReal.rpow_lt_rpow ha (show 0 < β by norm_num [β])
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num [β]) (by norm_num))
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hpow).ne')

private theorem holeMass {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hB : energyBound μ intervals p lam w f 1) (n : ℕ) {r : ℝ} (hr : 0 < r)
    (hr₄ : r ≤ 1/4) :
    (∫⁻ x in Icc (center n - r) (center n + r), f x ∂μ) ≤ holeConst * (E r) ^ β := by
  have h_ann : ∀ j : ℕ, (∫⁻ x in annulus (center n) r j, f x ∂μ) ≤
      ((2 : ℝ≥0∞) ^ β * (E r) ^ β) * ((2⁻¹ : ℝ≥0∞) ^ β) ^ j := by
    intro j
    let t := r * (1/2 : ℝ)^j
    have ht : 0 < t := by dsimp [t]; positivity
    have htr : t ≤ r := by dsimp [t]; grw [pow_half_le_one, mul_one]
    have hv : (E (2*t)) ^ (7/6 : ℝ) ≠ 0 := by
      exact (rpow_pos (by positivity : 0 < E (2*t)) ENNReal.ofReal_ne_top).ne'
    have hv' : (E (2*t)) ^ (7/6 : ℝ) ≠ ∞ :=
      rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have hSI : annulus (center n) r j ⊆ Icc (center n - t) (center n + t) := by
      intro x hx
      have hh := abs_le.mp hx.2
      exact ⟨by linarith, by linarith⟩
    have hw : ∀ x ∈ annulus (center n) r j, (E (2*t)) ^ (7/6 : ℝ) ≤ w x := by
      intro x hx
      have hl := hx.1
      have hu := hx.2
      change |x - center n| ≤ t at hu
      rw [w_near (hu.trans (htr.trans hr₄))]
      apply ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
      rw [pow_succ, ← mul_assoc] at hl
      change t * (1/2) ≤ |x - center n| at hl
      linarith
    refine (fMass hf hB (by linarith) (annulus_meas ..) hSI hv hv' hw).trans_eq ?_
    rw [show center n + t - (center n - t) = 2*t by ring, ← rpow_mul, ← rpow_E_add (by positivity)]
    rw [show θ + (7/6 : ℝ) * (-(1/2)) = β by norm_num [θ, β]]
    dsimp only [t, E]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num [β])]
    rw [ENNReal.ofReal_mul hr.le, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num [β]), ENNReal.ofReal_pow (by norm_num)]
    rw [← ENNReal.rpow_natCast, ← rpow_mul, mul_comm (j : ℝ) β, rpow_mul, ENNReal.rpow_natCast]
    rw [show ENNReal.ofReal (1/2) = (2⁻¹ : ℝ≥0∞) by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]; simp, ENNReal.ofReal_ofNat]
    ac_rfl
  refine (lintegral_mono_set (annuli_cover hr)).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [lintegral_singleton, measure_singleton, mul_zero, zero_add]
  refine (lintegral_iUnion_le _ _).trans ((ENNReal.tsum_le_tsum h_ann).trans_eq ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  unfold holeConst
  ac_rfl


private noncomputable def indices (a b : ℝ) : Finset ℕ :=
  (Finset.range (⌈max b 0⌉₊ + 1)).filter fun n => center n ∈ Icc a b

private theorem indices_mem {a b : ℝ} {n : ℕ} :
    n ∈ indices a b ↔ center n ∈ Icc a b := by
  classical
  simp only [indices, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro h
  have hn : (n : ℝ) ≤ center n := by
    simp only [center]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (n : ℝ) - 1 by linarith)]
  exact_mod_cast hn.trans (h.2.trans ((le_max_left _ _).trans (Nat.le_ceil _)))

private theorem card_bound {s : Finset ℕ} {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ n ∈ s, center n ∈ Icc a b) :
    (s.card : ℝ) ≤ 1 + (b-a) ^ (1/2 : ℝ) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
    positivity
  let lo := s.min' hne
  let hi := s.max' hne
  have hlo := hs lo (s.min'_mem hne)
  have hhi := hs hi (s.max'_mem hne)
  have hle : lo ≤ hi := s.min'_le _ (s.max'_mem hne)
  have hcard : s.card ≤ hi - lo + 1 := by
    calc
      s.card ≤ (Finset.Icc lo hi).card :=
        Finset.card_le_card fun n hn => Finset.mem_Icc.mpr ⟨s.min'_le _ hn, s.le_max' _ hn⟩
      _ = hi - lo + 1 := by
        rw [Nat.card_Icc]
        omega
  have hle' : (lo : ℝ) ≤ hi := by exact_mod_cast hle
  have hcard' : (s.card : ℝ) ≤ (hi : ℝ) - lo + 1 := by
    exact_mod_cast hcard
  have hsq : ((hi : ℝ) - lo)^2 ≤ b-a := by
    have hh : center hi - center lo ≤ b-a := by linarith [hhi.2, hlo.1]
    simp only [center] at hh
    nlinarith [mul_nonneg (show 0 ≤ (lo : ℝ) by positivity) (sub_nonneg.mpr hle')]
  have hroot : (hi : ℝ) - lo ≤ Real.sqrt (b-a) := by
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr hab), Real.sqrt_nonneg (b-a)]
  rw [← Real.sqrt_eq_rpow]
  linarith

private theorem hole_disjoint {s : Finset ℕ} {r : ℝ} (hr : r ≤ 1/4) :
    (↑s : Set ℕ).PairwiseDisjoint (fun n => Icc (center n - r) (center n + r)) := by
  intro i _ j _ hij
  refine disjoint_left.mpr fun x hxi hxj => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · linarith [center_gap h, hxi.2, hxj.1]
  · linarith [center_gap h, hxi.1, hxj.2]

private theorem largeMass {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hB : energyBound μ intervals p lam w f 1) {a b : ℝ} (h : a < b)
    (hl : 1/8 ≤ b-a) :
    (∫⁻ x in Icc a b, f x ∂μ) ≤ (1 + 24 * holeConst) * (E (b-a)) ^ θ := by
  let s := indices (a-1/4) (b+1/4)
  let A : Set ℝ := Icc a b ∩ {x | w x = 1}
  let U := ⋃ n ∈ s, Icc (center n - 1/4) (center n + 1/4)
  have hcover : Icc a b ⊆ A ∪ U := by
    intro x hx
    by_cases he : w x = 1
    · exact Or.inl ⟨hx, he⟩
    · right
      have hnot : ¬ ∀ n : ℕ, 1/4 ≤ |x - center n| := fun hn => he (w_away hn)
      push Not at hnot
      obtain ⟨n, hn⟩ := hnot
      have hn' := abs_lt.mp hn
      refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · exact indices_mem.mpr ⟨by linarith [hx.1, hn'.2], by linarith [hx.2, hn'.1]⟩
      · exact ⟨by linarith, by linarith⟩
  have hAm : MeasurableSet A := measurableSet_Icc.inter (w_measurable (measurableSet_singleton _))
  have hA : (∫⁻ x in A, f x ∂μ) ≤ (E (b-a)) ^ θ := by
    simpa using fMass hf hB h hAm inter_subset_left (v := 1) one_ne_zero one_ne_top
      (fun x hx => le_of_eq hx.2.symm)
  have hU : (∫⁻ x in U, f x ∂μ) ≤ (s.card : ℝ≥0∞) * holeConst := by
    unfold U
    rw [lintegral_biUnion_finset (hole_disjoint (by norm_num)) (fun _ _ => measurableSet_Icc)]
    calc
      _ ≤ ∑ _n ∈ s, holeConst :=
        Finset.sum_le_sum fun n _ => (holeMass hf hB n (by norm_num) le_rfl).trans
          (by
            have hh : (E (1/4))^β ≤ 1 := by
              rw [← one_rpow β]
              exact rpow_le_rpow (by norm_num [E]) (by norm_num [β])
            exact (mul_le_mul' le_rfl hh).trans_eq (mul_one _))
      _ = _ := by simp [nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≤ 24 * (b-a)^θ := by
    have hc := card_bound (s := s) (show a-1/4≤b+1/4 by linarith)
      (fun _ hn => indices_mem.mp hn)
    rw [show b+1/4-(a-1/4)=b-a+1/2 by ring, ← Real.sqrt_eq_rpow] at hc
    have hx : 0 ≤ b-a := sub_nonneg.mpr h.le
    by_cases hsmall : b-a ≤ 1
    · have hs : Real.sqrt (b-a+1/2) ≤ 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ b-a+1/2 by linarith)]
      have he : b-a ≤ (b-a)^θ := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr h) hsmall
          (show θ ≤ 1 by norm_num [θ])
      linarith
    · have h1 : 1 ≤ b-a := le_of_not_ge hsmall
      have hs : Real.sqrt (b-a+1/2) ≤ 2 * Real.sqrt (b-a) := by
        nlinarith [Real.sq_sqrt hx, Real.sq_sqrt (show 0 ≤ b-a+1/2 by linarith),
          Real.sqrt_nonneg (b-a)]
      have hg : 1 ≤ (b-a)^θ := Real.one_le_rpow h1 (by norm_num [θ])
      have he : Real.sqrt (b-a) ≤ (b-a)^θ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [θ])
      linarith
  have hcard' : (s.card : ℝ≥0∞) ≤ 24 * (E (b-a)) ^ θ := by
    have hc := ENNReal.ofReal_le_ofReal hcard
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 24), ← ENNReal.ofReal_rpow_of_nonneg
      (sub_nonneg.mpr h.le) (by norm_num [θ])] at hc
    simpa [E] using hc
  calc
    _ ≤ (∫⁻ x in A, f x ∂μ) + ∫⁻ x in U, f x ∂μ :=
      (lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)
    _ ≤ (E (b-a)) ^ θ + (24 * (E (b-a)) ^ θ) * holeConst :=
      add_le_add hA (hU.trans (by gcongr))
    _ = _ := by rw [add_mul, one_mul, mul_right_comm (24 : ℝ≥0∞)]


private noncomputable def ratio : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (7/6 : ℝ)

private theorem ratio_finite : ratio ≠ ∞ :=
  rpow_ne_top_of_nonneg (by norm_num) (by norm_num)

private theorem ratio_ge_one : 1 ≤ ratio := by
  unfold ratio
  simpa using rpow_le_rpow (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (by norm_num : 0 ≤ (7/6 : ℝ))

private theorem weight_ratio {x y : ℝ} (hxy : dist x y ≤ infDist x centers) :
    w y ≤ ratio * w x := by
  let d := infDist x centers
  have hd : 0 ≤ d := infDist_nonneg
  by_cases h₄ : d ≤ 1/4
  · have h : infDist y centers ≤ 2*d := by
      have hl := (Metric.lipschitz_infDist_pt (s := centers)).dist_le_mul y x
      simp only [NNReal.coe_one, one_mul, dist_comm y x, Real.dist_eq] at hl
      rw [Real.dist_eq] at hxy
      dsimp [d]
      linarith [le_abs_self (infDist y centers - infDist x centers)]
    have hx : w x = (E (4*d)) ^ (7/6 : ℝ) := by
      unfold w
      rw [min_eq_right (Real.rpow_le_one (by positivity) (by linarith) (by norm_num))]
      exact (ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)).symm
    have hy : w y ≤ (E (4 * infDist y centers)) ^ (7/6 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) infDist_nonneg : 0 ≤ 4 * infDist y centers) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    have hy' : (E (4 * infDist y centers)) ^ (7/6 : ℝ) ≤ (E (4*(2*d))) ^ (7/6 : ℝ) :=
      rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) (by norm_num)
    refine hy.trans (hy'.trans_eq ?_)
    rw [hx, ratio, show 4*(2*d) = 2*(4*d) by ring]
    simp only [E, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (7/6:ℝ))]
  · have hx : w x = 1 := by
      apply w_away
      intro n
      have hh := infDist_le_dist_of_mem (s := centers) (x := x) (y := center n) ⟨n, rfl⟩
      rw [Real.dist_eq] at hh
      exact (le_of_not_ge h₄).trans hh
    rw [hx, mul_one]
    exact (w_le_one y).trans ratio_ge_one

private noncomputable def testConst : ℝ≥0∞ :=
  (1 + 24 * holeConst) + ratio + (holeConst * (2 : ℝ≥0∞)^β * (8 : ℝ≥0∞)^(7/12 : ℝ))

private theorem testConst_finite : testConst ≠ ∞ := by
  unfold testConst
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨
    ENNReal.add_ne_top.mpr ⟨one_ne_top, ENNReal.mul_ne_top (by norm_num) holeConst_finite⟩,
    ratio_finite⟩, ENNReal.mul_ne_top (ENNReal.mul_ne_top holeConst_finite
      (rpow_ne_top_of_nonneg (by norm_num [β]) (by norm_num)))
      (rpow_ne_top_of_nonneg (by norm_num) (by norm_num))⟩

/-- A cube test uses the maximum of the weight on that interval and its L¹ input mass. -/
private theorem mass_upper {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hB : energyBound μ intervals p lam w f 1) {a b : ℝ} (h : a < b) :
    ∃ U : ℝ≥0∞, (∀ x ∈ Icc a b, w x ≤ U) ∧
      (∫⁻ x in Icc a b, f x ∂μ) * U ^ (1/2 : ℝ) ≤ testConst * (E (b-a)) ^ θ := by
  let l := b-a
  have hl : 0 < l := sub_pos.mpr h
  by_cases hb : 1/8 ≤ l
  · refine ⟨1, fun x _ => w_le_one x, ?_⟩
    rw [one_rpow, mul_one]
    refine (largeMass hf hB h hb).trans ?_
    gcongr
    unfold testConst
    exact (le_self_add.trans le_self_add)
  by_cases hn : ∃ x ∈ Icc a b, ∃ n : ℕ, |x - center n| < l
  · obtain ⟨x, hx, n, hn⟩ := hn
    have hI : Icc a b ⊆ Icc (center n - 2*l) (center n + 2*l) := by
      intro y hy
      have habs := abs_lt.mp hn
      exact ⟨by linarith [hx.1, hx.2, hy.1, hy.2], by linarith [hx.1, hx.2, hy.1, hy.2]⟩
    refine ⟨(E (8*l)) ^ (7/6 : ℝ), ?_, ?_⟩
    · intro y hy
      have ha := hI hy
      have hh : |y - center n| ≤ 2*l := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
      rw [w_near (hh.trans (by linarith [lt_of_not_ge hb]))]
      exact rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) (by norm_num)
    · have hm := (lintegral_mono_set hI).trans
          (holeMass hf hB n (show 0 < 2*l by linarith) (show 2*l ≤ 1/4 by linarith [lt_of_not_ge hb]))
      calc
        _ ≤ (holeConst * (E (2*l)) ^ β) * ((E (8*l)) ^ (7/6 : ℝ)) ^ (1/2 : ℝ) := by gcongr
        _ = (holeConst * (2 : ℝ≥0∞)^β * (8 : ℝ≥0∞)^(7/12 : ℝ)) * (E l)^θ := by
          rw [← rpow_mul, show (7/6 : ℝ) * (1/2) = 7/12 by norm_num]
          simp only [E, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
            ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8), ENNReal.ofReal_ofNat,
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num [β] : 0 ≤ β),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (7/12:ℝ))]
          rw [show θ = β + 7/12 by norm_num [θ, β], rpow_E_add hl]
          ac_rfl
        _ ≤ _ := by gcongr; exact le_add_self
  · have hdist : ∀ x ∈ Icc a b, l ≤ infDist x centers := by
      intro x hx
      obtain ⟨n, he⟩ := nearest x
      by_contra! hh
      exact hn ⟨x, hx, n, he.symm ▸ hh⟩
    have hda := hdist a (left_mem_Icc.mpr h.le)
    have ha : w a ≠ 0 := by
      unfold w
      apply (ENNReal.ofReal_pos.mpr ?_).ne'
      exact lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
    have ha' : w a ≠ ∞ := (w_le_one a).trans_lt one_lt_top |>.ne
    have hax : ∀ x ∈ Icc a b, dist a x ≤ l := by
      intro x hx
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    let v := w a / ratio
    have hv : v ≠ 0 := (ENNReal.div_pos_iff.mpr ⟨ha, ratio_finite⟩).ne'
    have hv' : v ≠ ∞ := ENNReal.div_ne_top ha' (lt_of_lt_of_le zero_lt_one ratio_ge_one).ne'
    have hw : ∀ x ∈ Icc a b, v ≤ w x := by
      intro x hx
      apply (ENNReal.div_le_iff_le_mul (Or.inl (lt_of_lt_of_le zero_lt_one ratio_ge_one).ne')
        (Or.inl ratio_finite)).2
      rw [mul_comm]
      exact weight_ratio (by rw [dist_comm]; exact (hax x hx).trans (hdist x hx))
    refine ⟨ratio * w a, fun x hx => weight_ratio ((hax x hx).trans hda), ?_⟩
    have hm := fMass hf hB h measurableSet_Icc (Subset.rfl) hv hv' hw
    calc
      _ ≤ ((E l)^θ * v ^ (-(1/2) : ℝ)) * (ratio * w a)^(1/2 : ℝ) := by gcongr
      _ = ratio * (E l)^θ := by
        rw [rpow_neg]
        have hnz : ratio ≠ 0 := (lt_of_lt_of_le zero_lt_one ratio_ge_one).ne'
        have hm : v * ratio ^ 2 = ratio * w a := by
          dsimp [v]
          rw [pow_two, ← mul_assoc, ENNReal.div_mul_cancel hnz ratio_finite, mul_comm]
        rw [← hm, mul_rpow_of_nonneg _ _ (by norm_num), ← rpow_natCast, ← rpow_mul]
        norm_num
        rw [mul_assoc, ← mul_assoc (v ^ (1/2 : ℝ))⁻¹, ENNReal.inv_mul_cancel
          (rpow_pos (pos_iff_ne_zero.mpr hv) hv').ne' (rpow_ne_top_of_nonneg (by norm_num) hv'), one_mul, mul_comm]
      _ ≤ _ := by
        gcongr
        unfold testConst
        exact (le_add_self.trans le_self_add)

private theorem testing_holds : testing μ intervals p lam w := by
  refine ⟨(testConst^2).toNNReal, ?_⟩
  rintro _ ⟨a,b,hab,rfl⟩ f hf _ hB _ ⟨c,d,hcd,rfl⟩
  obtain ⟨U, hU, hm⟩ := mass_upper hf.1 hB hab
  let t := E (b-a)
  let z := E (d-c)
  let L := ∫⁻ x in Icc a b, f x ∂μ
  have ht : 0 < b-a := sub_pos.mpr hab
  have hz : 0 < d-c := sub_pos.mpr hcd
  have ht0 : t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hfin : testConst^2 ≠ ∞ := pow_ne_top testConst_finite
  have hmin : min t z ≤ t^θ * z^lam := by
    have htl : t = t^θ * t^lam := by rw [← rpow_E_add ht, show θ + lam = 1 by norm_num [θ, lam], rpow_one]
    have hzl : z = z^θ * z^lam := by rw [← rpow_E_add hz, show θ + lam = 1 by norm_num [θ, lam], rpow_one]
    rcases le_total t z with htz | hzt
    · rw [min_eq_left htz]
      exact htl.trans_le (by gcongr)
    · rw [min_eq_right hzt]
      exact hzl.trans_le (by gcongr)
  have hvol : μ (Icc c d ∩ Icc a b) ≤ min t z := le_min
    (volume_bound inter_subset_right) (volume_bound inter_subset_left)
  have hrp : ∀ y : ℝ≥0∞, y ^ p = y^2 := fun y => ENNReal.rpow_natCast y 2
  have hsq : (U ^ (1/2 : ℝ)) ^ 2 = U := by
    rw [← rpow_natCast, ← rpow_mul]
    norm_num
  have ht2 : t^2 ≠ 0 := pow_ne_zero 2 ht0
  have ht2' : t^2 ≠ ∞ := pow_ne_top ENNReal.ofReal_ne_top
  change (∫⁻ x in Icc c d, (indicator (Icc a b) (fun _ => avg μ (Icc a b) f) x)^p * w x ∂μ)
    ≤ ((testConst^2).toNNReal : ℝ≥0∞) * μ (Icc c d) ^ lam
  rw [ENNReal.coe_toNNReal hfin, Real.volume_Icc]
  have hind : (∫⁻ x in Icc c d, (indicator (Icc a b) (fun _ => avg μ (Icc a b) f) x)^p * w x ∂μ)
      = ∫⁻ x in Icc c d ∩ Icc a b, (L/t)^2 * w x ∂μ := by
    simp only [avg, Real.volume_Icc, hrp, L, t]
    calc
      _ = ∫⁻ x in Icc c d, (Icc a b).indicator
          (fun y => ((∫⁻ z in Icc a b, f z ∂μ) / E (b-a))^2 * w y) x ∂μ := by
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ Icc a b <;> simp [hx]
      _ = _ := by
        rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, inter_comm]
  rw [hind]
  calc
    _ ≤ ((L/t)^2 * U) * μ (Icc c d ∩ Icc a b) := by
      rw [← @Measure.restrict_apply_univ _ _ μ (Icc c d ∩ Icc a b), ← lintegral_const]
      exact setLIntegral_mono' (measurableSet_Icc.inter measurableSet_Icc)
        (fun x hx => by gcongr; exact hU x hx.2)
    _ ≤ ((L/t)^2 * U) * (t^θ * z^lam) := by gcongr; exact hvol.trans hmin
    _ = ((L * U ^ (1/2 : ℝ)) ^ 2 / t^2) * (t^θ * z^lam) := by
      have hsq' : (U ^ ((2 : ℝ)⁻¹)) ^ 2 = U := by
        simpa only [div_eq_mul_inv, one_mul] using hsq
      simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow, one_mul, hsq']
      ac_rfl
    _ ≤ ((testConst * t^θ) ^ 2 / t^2) * (t^θ * z^lam) := by gcongr
    _ = testConst^2 * z^lam := by
      rw [mul_pow, div_eq_mul_inv]
      have hpower : (t^θ)^2 * t^θ = t^2 := by
        rw [← rpow_natCast t, ← rpow_natCast (t^θ), ← rpow_mul, ← rpow_E_add ht]
        congr 1
        norm_num [θ]
      calc
        _ = testConst^2 * z^lam * (((t^θ)^2 * t^θ) * (t^2)⁻¹) := by ac_rfl
        _ = _ := by rw [hpower, ENNReal.mul_inv_cancel ht2 ht2', mul_one]


/-- The first N square centers carry spikes of width 1/(8N). -/
private noncomputable def rad (N : ℕ) : ℝ := (4 * (N : ℝ))⁻¹

private noncomputable def peak (N : ℕ) : ℝ≥0∞ := (N : ℝ≥0∞) ^ (11/12 : ℝ) / 4

private def spike (N n : ℕ) : Set ℝ :=
  Icc (center n + rad N / 2) (center n + rad N)

private noncomputable def sample (N : ℕ) : ℝ → ℝ≥0∞ :=
  (⋃ n ∈ Finset.range N, spike N n).indicator (fun _ => peak N)

private theorem rad_pos {N : ℕ} (hN : 0 < N) : 0 < rad N := by
  unfold rad
  positivity

private theorem rad_small {N : ℕ} (hN : 0 < N) : rad N ≤ 1/4 := by
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold rad
  rw [show (1/4 : ℝ) = (4:ℝ)⁻¹ by ring]
  exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by linarith)

private theorem E_rad {N : ℕ} (hN : 0 < N) : E (rad N) = (4 * (N : ℝ≥0∞))⁻¹ := by
  unfold rad E
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  simp

private theorem loc_of_bound {f : ℝ → ℝ≥0∞} {K : ℝ≥0∞}
    (hf : Measurable f) (hK : K ≠ ∞) (hle : ∀ x, f x ≤ K) :
    locIntegrable μ intervals f := by
  refine ⟨hf, ?_⟩
  rintro _ ⟨a,b,hab,rfl⟩
  have hle' := lintegral_mono (μ := μ.restrict (Icc a b)) hle
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc] at hle'
  exact hle'.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top))

private theorem peak_finite (N : ℕ) : peak N ≠ ∞ := by
  unfold peak
  exact ENNReal.div_ne_top (rpow_ne_top_of_nonneg (by norm_num) (by simp)) (by norm_num)

private theorem sample_meas (N : ℕ) : Measurable (sample N) :=
  measurable_const.indicator (MeasurableSet.iUnion fun _n =>
    MeasurableSet.iUnion fun _ => measurableSet_Icc)

private theorem sample_le (N : ℕ) (x : ℝ) : sample N x ≤ peak N := by
  classical
  unfold sample
  by_cases h : x ∈ ⋃ n ∈ Finset.range N, spike N n
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    exact zero_le

private theorem sample_energy_pt {N : ℕ} (hN : 0 < N) {n : ℕ} {x : ℝ}
    (hx : x ∈ spike N n) :
    (peak N)^p * w x ≤ (N : ℝ≥0∞)^θ / 16 := by
  let v : ℝ≥0∞ := N
  have hv : v ≠ 0 := by simp [v, hN.ne']
  have hv' : v ≠ ∞ := by simp [v]
  have hdist : |x-center n| ≤ rad N := by
    change center n + rad N/2 ≤ x ∧ x ≤ center n + rad N at hx
    exact abs_le.mpr ⟨by linarith [hx.1, rad_pos hN], by linarith [hx.2]⟩
  have hw : w x ≤ v ^ (-(7/6) : ℝ) := by
    rw [w_near (hdist.trans (rad_small hN))]
    have he : E (4 * rad N) = v⁻¹ := by
      unfold rad E
      rw [show 4 * (4 * (N : ℝ))⁻¹ = (N : ℝ)⁻¹ by
        have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp
      , ENNReal.ofReal_inv_of_pos (by positivity)]
      simp [v]
    rw [show -(7/6 : ℝ) = -1 * (7/6) by ring, rpow_mul, rpow_neg, rpow_one, ← he]
    exact rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) (by norm_num)
  refine (mul_le_mul' le_rfl hw).trans_eq ?_
  simp only [peak, ← show v = (N : ℝ≥0∞) from rfl, div_eq_mul_inv]
  rw [mul_rpow_of_nonneg _ _ (by norm_num), ← rpow_mul]
  change v ^ ((11/12 : ℝ)*p) * (4⁻¹ : ℝ≥0∞)^p * v^ (-(7/6) : ℝ) = v^θ/16
  rw [show (11/12 : ℝ) * p = 11/6 by norm_num [p]]
  rw [mul_right_comm, ← rpow_add _ _ hv hv', show (11/6:ℝ) + -(7/6:ℝ) = θ by norm_num [θ]]
  have he : ((4 : ℝ≥0∞)⁻¹)^p = (16 : ℝ≥0∞)⁻¹ := by
    rw [show ((4 : ℝ≥0∞)⁻¹)^p = ((4 : ℝ≥0∞)⁻¹)^2 from ENNReal.rpow_natCast _ 2,
      ← ENNReal.inv_pow]
    norm_num
  rw [he, div_eq_mul_inv]

private theorem sample_unit {N : ℕ} (hN : 0 < N) :
    energyBound μ intervals p lam w (sample N) 1 := by
  rintro _ ⟨a,b,hab,rfl⟩
  let S := (Finset.range N).filter fun n => center n ∈ Icc (a - rad N) b
  let U := ⋃ n ∈ S, spike N n
  let t := E (b-a)
  let v : ℝ≥0∞ := N
  let k := v^θ / 16
  have ht : 0 < b-a := sub_pos.mpr hab
  have hv : v ≠ 0 := by simp [v, hN.ne']
  have hv' : v ≠ ∞ := by simp [v]
  have hUm : MeasurableSet U :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc
  have hpt : ∀ x ∈ Icc a b, (sample N x)^p * w x ≤ U.indicator (fun _ => k) x := by
    intro x hx
    classical
    unfold sample
    by_cases hxs : x ∈ ⋃ n ∈ Finset.range N, spike N n
    · rw [indicator_of_mem hxs]
      obtain ⟨n, hn⟩ := mem_iUnion.mp hxs
      obtain ⟨hnN, hnx⟩ := mem_iUnion.mp hn
      have hnS : n ∈ S := Finset.mem_filter.mpr ⟨hnN, by
        change center n + rad N/2 ≤ x ∧ x ≤ center n + rad N at hnx
        exact ⟨by linarith [hx.1, hnx.2], by linarith [hx.2, hnx.1, rad_pos hN]⟩⟩
      rw [indicator_of_mem (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hnS, hnx⟩⟩ : x ∈ U)]
      exact sample_energy_pt hN hnx
    · rw [indicator_of_notMem hxs, zero_rpow_of_pos (by norm_num : 0 < p), zero_mul]
      exact zero_le
  have hvol : μ (U ∩ Icc a b) ≤ min t ((S.card : ℝ≥0∞) * v⁻¹) := by
    refine le_min (volume_bound inter_subset_right) ((measure_mono inter_subset_left).trans ?_)
    have hdis : (↑S : Set ℕ).PairwiseDisjoint (spike N) := by
      intro i hi j hj hij
      refine (hole_disjoint (s := S) (r := rad N) (rad_small hN) hi hj hij).mono ?_ ?_
      all_goals
        intro x hx
        change center _ + rad N/2 ≤ x ∧ x ≤ center _ + rad N at hx
        exact ⟨by linarith [hx.1, rad_pos hN], hx.2⟩
    unfold U
    rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_Icc)]
    calc
      _ ≤ ∑ _n ∈ S, v⁻¹ := by
        apply Finset.sum_le_sum
        intro n _
        rw [spike, Real.volume_Icc, show center n + rad N - (center n + rad N/2) = rad N/2 by ring]
        refine (ENNReal.ofReal_le_ofReal (show rad N/2 ≤ rad N by linarith [rad_pos hN])).trans ?_
        change E (rad N) ≤ v⁻¹
        rw [E_rad hN]
        exact ENNReal.inv_le_inv.mpr (by simpa using mul_le_mul' (show (1 : ℝ≥0∞) ≤ 4 by norm_num) (le_rfl (a := v)))
      _ = _ := by simp [nsmul_eq_mul]
  have hcardN : (S.card : ℝ≥0∞) ≤ v := by
    change (S.card : ℝ≥0∞) ≤ (N : ℝ≥0∞)
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _) : S.card ≤ (Finset.range N).card)
      |>.trans_eq (Finset.card_range _)
  have hlen : (S.card : ℝ) ≤ 1 + Real.sqrt (b-a+rad N) := by
    simpa only [← Real.sqrt_eq_rpow, sub_sub_eq_add_sub, add_comm, add_left_comm, add_assoc,
      show b + rad N - a = b-a+rad N by ring] using
      card_bound (s := S) (show a-rad N ≤ b by linarith [rad_pos hN]) fun n hn => (Finset.mem_filter.mp hn).2
  have hcard : (S.card : ℝ≥0∞) ≤ 3 * (max 1 t) ^ (1/2 : ℝ) := by
    have hr := rad_small hN
    have hreal : (S.card : ℝ) ≤ 3 * (max 1 (b-a)) ^ (1/2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hroot : Real.sqrt (b-a+rad N) ≤ 2*Real.sqrt (max 1 (b-a)) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ b-a+rad N by linarith [rad_pos hN]),
          Real.sq_sqrt (show 0 ≤ max 1 (b-a) by positivity), Real.sqrt_nonneg (max 1 (b-a)),
          le_max_left (1:ℝ) (b-a), le_max_right (1:ℝ) (b-a)]
      have h1 : 1 ≤ Real.sqrt (max 1 (b-a)) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_max_left (1:ℝ) (b-a))
      linarith
    have he := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ← ENNReal.ofReal_rpow_of_nonneg
      (show 0 ≤ max 1 (b-a) by positivity) (by norm_num), ENNReal.ofReal_max] at he
    simpa [E, t] using he
  have hcalc : k * min t ((S.card : ℝ≥0∞) * v⁻¹) ≤ t^lam := by
    have hk : k ≤ v^θ := by
      unfold k
      exact (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).2
        (by simpa using mul_le_mul' (le_rfl (a := v^θ)) (show (1:ℝ≥0∞) ≤ 16 by norm_num))
    have hpow : t = t^θ * t^lam := by
      rw [← rpow_E_add ht, show θ+lam=1 by norm_num [θ,lam], rpow_one]
    have hcan : v^θ * (v⁻¹)^θ = 1 := by
      rw [← mul_rpow_of_nonneg _ _ (by norm_num [θ]), ENNReal.mul_inv_cancel hv hv', one_rpow]
    by_cases hsmall : t ≤ v⁻¹
    · calc
        _ ≤ v^θ * t := mul_le_mul' hk (min_le_left ..)
        _ = (v^θ * t^θ) * t^lam := by
          calc
            _ = v^θ * (t^θ*t^lam) := congrArg (fun z => v^θ*z) hpow
            _ = _ := by ac_rfl
        _ ≤ (v^θ * (v⁻¹)^θ) * t^lam := by gcongr
        _ = _ := by rw [hcan, one_mul]
    · have hinv : v⁻¹ ≤ t := le_of_not_ge hsmall
      have hcount : (S.card : ℝ≥0∞) ≤ 3 * v^lam * (max 1 t)^lam := by
        let d : ℝ≥0∞ := S.card
        have hp : d = d^lam * d^θ := by
          rw [← ENNReal.rpow_add_of_nonneg lam θ (by norm_num [lam]) (by norm_num [θ]),
            show lam+θ=1 by norm_num [θ,lam], rpow_one]
        calc
          _ = d^lam * d^θ := hp
          _ ≤ v^lam * (3 * (max 1 t) ^ (1/2 : ℝ))^θ := by gcongr
          _ = v^lam * (3^θ * (max 1 t)^lam) := by
            rw [mul_rpow_of_nonneg _ _ (by norm_num [θ]), ← rpow_mul, show (1/2:ℝ)*θ=lam by norm_num [θ,lam]]
          _ ≤ v^lam * (3 * (max 1 t)^lam) := by
            gcongr
            simpa only [rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le (show (1:ℝ≥0∞) ≤ 3 by norm_num)
              (show θ ≤ 1 by norm_num [θ])
          _ = _ := by ac_rfl
      have hvcan : v^θ * v^lam * v⁻¹ = 1 := by
        rw [← rpow_add _ _ hv hv', show θ+lam=1 by norm_num [θ,lam], rpow_one, ENNReal.mul_inv_cancel hv hv']
      by_cases ht1 : 1 ≤ t
      · rw [max_eq_right ht1] at hcount
        calc
          _ ≤ k * ((S.card : ℝ≥0∞) * v⁻¹) := by gcongr; exact min_le_right ..
          _ ≤ k * ((3 * v^lam * t^lam) * v⁻¹) := by gcongr
          _ = (3 * (16:ℝ≥0∞)⁻¹) * t^lam := by
            unfold k
            rw [div_eq_mul_inv]
            calc
              _ = (3 * (16:ℝ≥0∞)⁻¹) * t^lam * (v^θ*v^lam*v⁻¹) := by ac_rfl
              _ = _ := by rw [hvcan, mul_one]
          _ ≤ _ := by
            simpa only [one_mul] using mul_le_mul' (show (3:ℝ≥0∞)*16⁻¹ ≤ 1 by
              rw [← div_eq_mul_inv]
              exact (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).2 (by norm_num)) (le_rfl (a := t^lam))
      · rw [max_eq_left (le_of_not_ge ht1), one_rpow, mul_one] at hcard
        have hvc : v^θ * v⁻¹ = (v⁻¹)^lam := by
          have hvi : v ^ (-1 : ℝ) = v⁻¹ := by rw [rpow_neg, rpow_one]
          calc
            _ = v^θ * v^(-1:ℝ) := by rw [hvi]
            _ = (v⁻¹)^lam := by
              rw [← rpow_add _ _ hv hv', show θ + (-1:ℝ) = (-1:ℝ)*lam by norm_num [θ,lam],
                rpow_mul, hvi]
        calc
          _ ≤ k * ((S.card : ℝ≥0∞) * v⁻¹) := by gcongr; exact min_le_right ..
          _ ≤ k * (3 * v⁻¹) := by gcongr
          _ = (3 * (16:ℝ≥0∞)⁻¹) * (v⁻¹)^lam := by
            unfold k
            rw [div_eq_mul_inv, ← hvc]
            ac_rfl
          _ ≤ _ := by
            simpa only [one_mul] using mul_le_mul' (show (3:ℝ≥0∞)*16⁻¹ ≤ 1 by
              rw [← div_eq_mul_inv]
              exact (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).2 (by norm_num))
              (rpow_le_rpow hinv (by norm_num [lam]))
  change (∫⁻ x in Icc a b, (sample N x)^p * w x ∂μ) ≤ 1 * μ (Icc a b) ^ lam
  rw [one_mul, Real.volume_Icc]
  refine (setLIntegral_mono' measurableSet_Icc hpt).trans ?_
  rw [lintegral_indicator hUm, lintegral_const, Measure.restrict_apply_univ,
    Measure.restrict_apply hUm]
  exact (mul_le_mul' le_rfl hvol).trans hcalc


private def observationInterval (n : ℕ) : Set ℝ :=
  Icc (center n + 1/4) (center n + 1/2)

private theorem observation_weight {n : ℕ} {x : ℝ} (hx : x ∈ observationInterval n) : w x = 1 := by
  apply w_away
  intro m
  change center n+1/4 ≤ x ∧ x ≤ center n+1/2 at hx
  rcases lt_trichotomy m n with h | rfl | h
  · exact (show 1/4 ≤ x-center m by linarith [center_gap h, hx.1]).trans (le_abs_self _)
  · exact (show 1/4 ≤ x-center m by linarith [hx.1]).trans (le_abs_self _)
  · refine (show 1/4 ≤ -(x-center m) by linarith [center_gap h, hx.2]).trans (neg_le_abs _)

private theorem maximal_lower_bound {N n : ℕ} (hN : 0 < N) (hn : n < N) {x : ℝ}
    (hx : x ∈ observationInterval n) : peak N * E (rad N) ≤ maximal μ intervals (sample N) x := by
  let J := Icc (center n) (center n + 1/2)
  have hj : J ∈ intervals := intervals_Icc (by linarith)
  have hxj : x ∈ J := ⟨by linarith [hx.1], hx.2⟩
  refine le_trans ?_ (le_iSup (fun s : {s : Set ℝ // s ∈ intervals ∧ x ∈ s} =>
    avg μ s.1 (sample N)) ⟨J, hj, hxj⟩)
  have hsub : spike N n ⊆ J := by
    intro y hy
    exact ⟨by linarith [hy.1, rad_pos hN], by linarith [hy.2, rad_small hN]⟩
  have hl : (∫⁻ y in spike N n, sample N y ∂μ) = peak N * E (rad N/2) := by
    calc
      _ = ∫⁻ _y in spike N n, peak N ∂μ := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro y hy
        exact indicator_of_mem (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨Finset.mem_range.mpr hn, hy⟩⟩) _
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, spike, Real.volume_Icc,
          show center n + rad N - (center n + rad N/2) = rad N/2 by ring]
  unfold avg
  have hJ : μ J = E (1/2) := by
    dsimp [J]
    rw [Real.volume_Icc, add_sub_cancel_left]
  rw [hJ]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num [E])) (Or.inl ENNReal.ofReal_ne_top)).2
  calc
    _ = peak N * E (rad N/2) := by
      simp only [E, div_eq_mul_inv, ← mul_assoc,
        ENNReal.ofReal_mul (rad_pos hN).le]
      ring
    _ ≤ _ := hl.ge.trans (lintegral_mono_set hsub)

private theorem energy_lower_bound {N : ℕ} (hN : 0 < N) :
    (N : ℝ≥0∞) ^ (5/6 : ℝ) / 1024 ≤
      ∫⁻ x in Icc 0 (center N + 1), (maximal μ intervals (sample N) x)^p * w x ∂μ := by
  let U := ⋃ n ∈ Finset.range N, observationInterval n
  let v : ℝ≥0∞ := N
  have hv : v ≠ 0 := by simp [v, hN.ne']
  have hv' : v ≠ ∞ := by simp [v]
  have hUI : U ⊆ Icc 0 (center N + 1) := by
    intro x hx
    obtain ⟨n, hnx⟩ := mem_iUnion.mp hx
    obtain ⟨hn, hy⟩ := mem_iUnion.mp hnx
    have hg := center_gap (Finset.mem_range.mp hn)
    exact ⟨by linarith [hy.1, show 0 ≤ center n by exact sq_nonneg _],
      by linarith [hy.2]⟩
  have hDis : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint observationInterval := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hxi hxj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [hxi.2, hxj.1, center_gap h]
    · linarith [hxi.1, hxj.2, center_gap h]
  have hpt : ∀ x ∈ U, (peak N * E (rad N))^p ≤
      (maximal μ intervals (sample N) x)^p * w x := by
    intro x hx
    obtain ⟨n, hnx⟩ := mem_iUnion.mp hx
    obtain ⟨hn, hy⟩ := mem_iUnion.mp hnx
    rw [observation_weight hy, mul_one]
    exact rpow_le_rpow (maximal_lower_bound hN (Finset.mem_range.mp hn) hy) (by norm_num)
  have hUm : MeasurableSet U :=
    MeasurableSet.iUnion fun _n => MeasurableSet.iUnion fun _ => measurableSet_Icc
  have hvol : μ U = v * E (1/4) := by
    unfold U
    rw [measure_biUnion_finset hDis (fun _ _ => measurableSet_Icc)]
    simp only [observationInterval, Real.volume_Icc, show ∀ x : ℝ, x+1/2-(x+1/4)=1/4 by intro x; ring,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, v]
  have hprod : peak N * E (rad N) = v^(-β) / 16 := by
    rw [peak, E_rad hN, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    change (v ^ (11/12 : ℝ) / 4) * (4⁻¹ * v⁻¹) = v^(-β) / 16
    simp only [div_eq_mul_inv]
    have he : v⁻¹ = v^(-1:ℝ) := by rw [rpow_neg, rpow_one]
    rw [he]
    calc
      _ = (v^(11/12:ℝ) * v^(-1:ℝ)) * ((4:ℝ≥0∞)⁻¹ * 4⁻¹) := by
        simp only [div_eq_mul_inv]
        ac_rfl
      _ = _ := by
        rw [← rpow_add _ _ hv hv', show (11/12:ℝ)+(-1) = -β by norm_num [β],
          ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num [β, div_eq_mul_inv]
  have halg : (peak N * E (rad N))^p * (v * E (1/4)) = v^(5/6:ℝ)/1024 := by
    rw [hprod, div_rpow_of_nonneg _ _ (by norm_num), ← rpow_mul,
      show (-β)*p = -(1/6 : ℝ) by norm_num [β,p]]
    have hpow : (16 : ℝ≥0∞)^p = 256 := by rw [show (16 : ℝ≥0∞)^p = (16:ℝ≥0∞)^2 from rpow_natCast _ 2]; norm_num
    rw [hpow]
    have he : E (1/4) = (4:ℝ≥0∞)⁻¹ := by
      unfold E
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
      simp
    rw [he, div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ = (v^(-(1/6):ℝ) * v^ (1:ℝ)) * ((256:ℝ≥0∞)⁻¹ * (4:ℝ≥0∞)⁻¹) := by
        simp only [rpow_one, div_eq_mul_inv, one_mul]
        ac_rfl
      _ = _ := by
        rw [← rpow_add _ _ hv hv', show -(1/6:ℝ)+1 = 5/6 by norm_num,
          ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num [β, div_eq_mul_inv]
  refine halg.ge.trans ?_
  rw [← hvol, ← Measure.restrict_apply_univ, ← lintegral_const]
  exact (setLIntegral_mono' hUm hpt).trans (lintegral_mono_set hUI)

private theorem not_bounded : ¬ bounded μ intervals p lam w := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2048 * (C : ℝ) + 1)
  have hm0 : 0 < m := by
    have hm' : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast hm'
  let N := m^6
  have hN : 0 < N := pow_pos hm0 _
  let v : ℝ≥0∞ := N
  have hv : v ≠ 0 := by simp [v, hN.ne']
  have hv' : v ≠ ∞ := by simp [v]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hsize : μ (Icc 0 (center N + 1))^lam ≤ 2 * v^θ := by
    rw [Real.volume_Icc, sub_zero]
    have hh : center N + 1 ≤ 2 * (N:ℝ)^2 := by
      unfold center
      nlinarith
    refine (rpow_le_rpow (ENNReal.ofReal_le_ofReal hh) (by norm_num [lam])).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), mul_rpow_of_nonneg _ _ (by norm_num [lam])]
    simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by positivity : 0 ≤ (N:ℝ)), ENNReal.ofReal_natCast]
    change (2:ℝ≥0∞)^lam * (v^2)^lam ≤ 2 * v^θ
    rw [← rpow_natCast v, ← rpow_mul, show (↑(2:ℕ):ℝ)*lam=θ by norm_num [lam,θ]]
    gcongr
    simpa only [rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le
      (show (1:ℝ≥0∞) ≤ 2 by norm_num) (show lam ≤ 1 by norm_num [lam])
  have hB := hC (sample N) (loc_of_bound (sample_meas N) (peak_finite N) (sample_le N)) (sample_unit hN)
  have hI : Icc 0 (center N + 1) ∈ intervals :=
    intervals_Icc (by unfold center; positivity)
  have hbound : v^(5/6:ℝ)/1024 ≤ (C:ℝ≥0∞) * (2*v^θ) :=
    (energy_lower_bound hN).trans ((hB _ hI).trans (by gcongr))
  have hmul : v^(5/6:ℝ) ≤ (2048*(C:ℝ≥0∞))*v^θ := by
    apply ((ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).1 hbound).trans_eq
    have he : (2048:ℝ≥0∞)=2*1024 := by norm_num
    rw [he]
    ac_rfl
  have hθ0 : v^θ ≠ 0 := (rpow_pos (pos_iff_ne_zero.mpr hv) hv').ne'
  have hθfin : v^θ ≠ ∞ := rpow_ne_top_of_nonneg (by norm_num [θ]) hv'
  have hsmall : v^(1/6:ℝ) ≤ 2048*(C:ℝ≥0∞) := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hθ0) (Or.inl hθfin)).2
      (show v^(1/6:ℝ)*v^θ ≤ ((2048*(C:ℝ≥0∞))*v^θ) by
        rw [← rpow_add _ _ hv hv', show (1/6:ℝ)+θ=5/6 by norm_num [θ]]
        exact hmul) |>.trans_eq (ENNReal.mul_div_cancel_right hθ0 hθfin)
  have hv_eq : v^(1/6:ℝ) = (m : ℝ≥0∞) := by
    dsimp [v,N]
    rw [Nat.cast_pow, ← rpow_natCast, ← rpow_mul]
    norm_num
  rw [hv_eq] at hsmall
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top) hsmall
  simp [ENNReal.toReal_mul] at hr
  linarith


private noncomputable def coordinate : (Fin 1 → ℝ) ≃ᵐ ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ

private theorem coordinate_preserves : MeasurePreserving coordinate volume μ :=
  volume_preserving_funUnique (Fin 1) ℝ

private theorem coordinate_apply (x : Fin 1 → ℝ) : coordinate x = x 0 := rfl

private theorem coordinate_interval (a : Fin 1 → ℝ) (l : ℝ) :
    coordinate ⁻¹' Icc (a 0) (a 0+l) = Icc a (fun i => a i+l) := by
  ext x
  simp only [mem_preimage, mem_Icc, coordinate_apply, Pi.le_def]
  constructor
  · intro h
    exact ⟨fun i => (Subsingleton.elim i 0).symm ▸ h.1, fun i => (Subsingleton.elim i 0).symm ▸ h.2⟩
  · exact fun h => ⟨h.1 0, h.2 0⟩

private theorem intervals_pulled {S : Set ℝ} (hS : S ∈ intervals) :
    coordinate ⁻¹' S ∈ cubes 0 := by
  obtain ⟨a,b,hab,rfl⟩ := hS
  refine ⟨fun _ => a, b-a, sub_pos.mpr hab, ?_⟩
  rw [← coordinate_interval]
  simp

private theorem all_cubes_pulled {S : Set (Fin 1 → ℝ)} (hS : S ∈ cubes 0) :
    ∃ T ∈ intervals, S = coordinate ⁻¹' T := by
  obtain ⟨a,l,hl,rfl⟩ := hS
  exact ⟨Icc (a 0) (a 0+l), intervals_Icc (by linarith), (coordinate_interval _ _).symm⟩

private theorem interval_meas {S : Set ℝ} (hS : S ∈ intervals) : MeasurableSet S := by
  obtain ⟨a,b,_,rfl⟩ := hS
  exact measurableSet_Icc

private theorem coordinate_lintegral {S : Set ℝ} (hS : S ∈ intervals) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in coordinate ⁻¹' S, f (coordinate x)) = ∫⁻ y in S, f y ∂μ := by
  have hs := interval_meas hS
  rw [← lintegral_indicator (coordinate.measurable hs), ← lintegral_indicator hs]
  rw [← coordinate_preserves.lintegral_comp_emb coordinate.measurableEmbedding (S.indicator f)]
  apply lintegral_congr
  intro x
  by_cases hx : coordinate x ∈ S <;> simp [hx]

private theorem coordinate_volume {S : Set ℝ} (hS : S ∈ intervals) :
    volume (coordinate ⁻¹' S) = μ S :=
  coordinate_preserves.measure_preimage (interval_meas hS).nullMeasurableSet

private theorem energy_pull {f : ℝ → ℝ≥0∞} {C : ℝ≥0∞} :
    energyBound volume (cubes 0) p lam (w ∘ coordinate) (f ∘ coordinate) C ↔
      energyBound μ intervals p lam w f C := by
  constructor
  · intro h S hS
    have hi := h _ (intervals_pulled hS)
    dsimp only [Function.comp_apply] at hi
    rw [coordinate_lintegral hS (fun y => (f y)^p*w y), coordinate_volume hS] at hi
    exact hi
  · intro h S hS
    obtain ⟨T,hT,rfl⟩ := all_cubes_pulled hS
    change (∫⁻ x in coordinate ⁻¹' T, (fun y => (f y)^p*w y) (coordinate x)) ≤
      C * volume (coordinate ⁻¹' T)^lam
    rw [coordinate_lintegral hT (fun y => (f y)^p*w y), coordinate_volume hT]
    exact h _ hT

private theorem integrable_pull {f : ℝ → ℝ≥0∞} :
    locIntegrable volume (cubes 0) (f ∘ coordinate) ↔ locIntegrable μ intervals f := by
  constructor
  · rintro ⟨hm,hf⟩
    refine ⟨?_, ?_⟩
    · simpa [Function.comp_def] using hm.comp coordinate.symm.measurable
    · intro S hS
      have hh := hf _ (intervals_pulled hS)
      dsimp only [Function.comp_apply] at hh
      rwa [coordinate_lintegral hS] at hh
  · rintro ⟨hm,hf⟩
    refine ⟨hm.comp coordinate.measurable, ?_⟩
    intro S hS
    obtain ⟨T,hT,rfl⟩ := all_cubes_pulled hS
    simp only [Function.comp_apply, coordinate_lintegral hT]
    exact hf _ hT

private theorem avg_pull {f : ℝ → ℝ≥0∞} {S : Set ℝ} (hS : S ∈ intervals) :
    avg volume (coordinate ⁻¹' S) (f ∘ coordinate) = avg μ S f := by
  unfold avg
  simp only [Function.comp_apply, coordinate_lintegral hS, coordinate_volume hS]

private theorem maximal_pull {f : ℝ → ℝ≥0∞} :
    maximal volume (cubes 0) (f ∘ coordinate) = maximal μ intervals f ∘ coordinate := by
  funext x
  unfold maximal Function.comp
  apply le_antisymm
  · apply iSup_le
    rintro ⟨S,hS,hx⟩
    obtain ⟨T,hT,rfl⟩ := all_cubes_pulled hS
    change avg volume (coordinate ⁻¹' T) (f ∘ coordinate) ≤ _
    rw [avg_pull hT]
    exact le_iSup (fun t : {t : Set ℝ // t ∈ intervals ∧ coordinate x ∈ t} => avg μ t.1 f)
      ⟨T,hT,hx⟩
  · apply iSup_le
    rintro ⟨T,hT,hx⟩
    rw [← avg_pull hT]
    exact le_iSup (fun s : {s : Set (Fin 1 → ℝ) // s ∈ cubes 0 ∧ x ∈ s} =>
      avg volume s.1 (f ∘ coordinate)) ⟨coordinate ⁻¹' T, intervals_pulled hT, hx⟩

private theorem testing_pull : testing volume (cubes 0) p lam (w ∘ coordinate) := by
  obtain ⟨C,hC⟩ := testing_holds
  refine ⟨C, ?_⟩
  intro S hS F hFl hsupp hFE
  obtain ⟨T,hT,rfl⟩ := all_cubes_pulled hS
  let f := F ∘ coordinate.symm
  have hf : f ∘ coordinate = F := by ext x; simp [f]
  rw [← hf] at hFl hsupp hFE ⊢
  have hs : ∀ x ∉ T, f x = 0 := by
    intro x hx
    simpa using hsupp (coordinate.symm x) (by simpa using hx)
  have ho := hC T hT f (integrable_pull.mp hFl) hs (energy_pull.mp hFE)
  rw [avg_pull hT]
  have hind : (coordinate ⁻¹' T).indicator (fun _ => avg μ T f) =
      T.indicator (fun _ => avg μ T f) ∘ coordinate := by
    ext x
    by_cases hx : coordinate x ∈ T <;> simp [hx]
  rw [hind]
  exact energy_pull.mpr ho

end MorreyProof

open MorreyProof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2211_07974.main) := by
  intro h
  have hW : locIntegrable volume (cubes 0) (w ∘ coordinate) :=
    integrable_pull.mpr (loc_of_bound w_measurable one_ne_top w_le_one)
  obtain ⟨C,hC⟩ := h 0 p lam (w ∘ coordinate) (by norm_num [p]) (by norm_num [lam])
    (by norm_num [lam]) hW testing_pull
  apply not_bounded
  refine ⟨C, ?_⟩
  intro f hf hE
  have hm := hC (f ∘ coordinate) (integrable_pull.mpr hf) (energy_pull.mpr hE)
  rw [maximal_pull] at hm
  exact energy_pull.mp hm
