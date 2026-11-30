import OMAStatements.S_mo_351318


open Filter OMA.S_mo_351318
open scoped Topology BigOperators

private noncomputable def quadratic {n : ℕ} (a v : Fin n → ℝ) : ℝ :=
  ∑ i, a i * (v i) ^ 2

private theorem change_objective {n : ℕ} (a b x v : Fin n → ℝ) (t : ℝ) :
    objective a b (x + t • v) =
      objective a b x + t * linearChange a b x v + t ^ 2 * quadratic a v := by
  unfold objective linearChange quadratic
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem first_order {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b x : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hx : Feasible E f x) :
    (∀ y, Feasible E f y → objective a b x ≤ objective a b y) ↔
      ∀ v, E.mulVec v = 0 → (∀ i, x i = 0 → 0 ≤ v i) → 0 ≤ linearChange a b x v := by
  constructor
  · intro hmin v hv hactive
    have hfeas : ∀ᶠ t : ℝ in 𝓝[>] 0, Feasible E f (x + t • v) := by
      have heq (t : ℝ) : E.mulVec (x + t • v) = f := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.1, hv, smul_zero, add_zero]
      have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ x i + t * v i := by
        rw [eventually_all]
        intro i
        by_cases hi : x i = 0
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          simpa [hi] using mul_nonneg ht.le (hactive i hi)
        · have hpos := lt_of_le_of_ne (hx.2 i) (Ne.symm hi)
          have hct : ContinuousAt (fun t : ℝ => x i + t * v i) 0 := by fun_prop
          have hm : ∀ᶠ y : ℝ in 𝓝 (x i), 0 < y := isOpen_Ioi.mem_nhds hpos
          have ht : ∀ᶠ t : ℝ in 𝓝 0, 0 < x i + t * v i :=
            hct.eventually (by simpa only [zero_mul, add_zero] using hm)
          exact (ht.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le
      exact hnonneg.mono fun t ht => ⟨heq t, ht⟩
    by_contra! hneg
    have hct : ContinuousAt (fun t : ℝ => linearChange a b x v + t * quadratic a v) 0 := by fun_prop
    have hm : ∀ᶠ y : ℝ in 𝓝 (linearChange a b x v), y < 0 := isOpen_Iio.mem_nhds hneg
    have hsoon : ∀ᶠ t : ℝ in 𝓝[>] 0, linearChange a b x v + t * quadratic a v < 0 :=
      (hct.eventually (by simpa only [zero_mul, add_zero] using hm)).filter_mono nhdsWithin_le_nhds
    have he : ∀ᶠ _t : ℝ in 𝓝[>] 0, False := by
      filter_upwards [hfeas, hsoon, self_mem_nhdsWithin] with t ht hf (htpos : 0 < t)
      have hle := hmin _ ht
      rw [change_objective] at hle
      have hlt := mul_neg_of_pos_of_neg htpos hf
      nlinarith
    exact he.exists.choose_spec
  · intro hcert y hy
    let v := y - x
    have hv : E.mulVec v = 0 := by
      change E.mulVec (y - x) = 0
      rw [Matrix.mulVec_sub, hy.1, hx.1, sub_self]
    have hs : 0 ≤ linearChange a b x v := hcert v hv fun i hi => by
      simpa [v, hi] using hy.2 i
    have hq : 0 ≤ quadratic a v :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)
    have hy' : x + (1 : ℝ) • v = y := by simp [v]
    rw [← hy', change_objective]
    simp only [one_mul, one_pow]
    linarith

private theorem exists_optimum {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b x₀ : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hx₀ : Feasible E f x₀) :
    ∃ x, Feasible E f x ∧ ∀ y, Feasible E f y → objective a b x ≤ objective a b y := by
  let c : Fin n → ℝ := fun i => b i / a i
  let cost (x : Fin n → ℝ) := ∑ i, a i * (x i - c i) ^ 2
  have hshift (x : Fin n → ℝ) : cost x = objective a b x + ∑ i, b i ^ 2 / a i := by
    unfold cost objective
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold c
    field_simp [(ha i).ne']
    ring
  let S := {x | Feasible E f x ∧ cost x ≤ cost x₀}
  have hc : Continuous cost := by unfold cost; fun_prop
  have hE : Continuous (fun x : Fin n → ℝ => E.mulVec x) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hclosed : IsClosed S := by
    have hfeas : IsClosed {x | Feasible E f x} := by
      refine (isClosed_eq hE continuous_const).inter ?_
      have heq : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by ext; simp
      change IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i}
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact hfeas.inter (isClosed_le hc continuous_const)
  let r (i : Fin n) := Real.sqrt (cost x₀ / a i)
  have hnonneg : 0 ≤ cost x₀ := Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)
  have hsub : S ⊆ {x | ∀ i, x i ∈ Set.Icc (c i - r i) (c i + r i)} := by
    intro x hx i
    have hi : a i * (x i - c i) ^ 2 ≤ cost x :=
      Finset.single_le_sum (fun j _ => mul_nonneg (ha j).le (sq_nonneg (x j - c j))) (Finset.mem_univ i)
    have hbound : (x i - c i) ^ 2 ≤ cost x₀ / a i := by
      apply (le_div_iff₀ (ha i)).mpr
      simpa [mul_comm] using hi.trans hx.2
    have hr : (r i) ^ 2 = cost x₀ / a i := Real.sq_sqrt (div_nonneg hnonneg (ha i).le)
    rw [← hr] at hbound
    obtain ⟨hl, hu⟩ := abs_le_of_sq_le_sq' hbound (Real.sqrt_nonneg _)
    exact ⟨by linarith, by linarith⟩
  have hcompact : IsCompact S :=
    (isCompact_pi_infinite fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn ⟨x₀, hx₀, le_rfl⟩ hc.continuousOn
  refine ⟨x, hx.1, fun y hy => ?_⟩
  have hcost : cost x ≤ cost y := by
    by_cases h : cost y ≤ cost x₀
    · exact hmin ⟨hy, h⟩
    · exact hx.2.trans (le_of_not_ge h)
  rw [hshift, hshift] at hcost
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_351318.main := by
  classical
  intro m n E f a b ha hex
  have cand_of_min (x : Fin n → ℝ) (hx : Feasible E f x)
      (hm : ∀ y, Feasible E f y → objective a b x ≤ objective a b y) : Candidate E f a b x := by
    have hl := (first_order E f a b x ha hx).mp hm
    refine ⟨hx, fun v hv hs => ?_⟩
    have hpos := hl v hv fun i hi => le_of_eq (hs i hi).symm
    have hneg := hl (-v) (by rw [Matrix.mulVec_neg, hv, neg_zero]) fun i hi => by simp [hs i hi]
    have he : linearChange a b x (-v) = -linearChange a b x v := by
      unfold linearChange
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [he] at hneg
    linarith
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨z, hz, hzmin⟩ := exists_optimum E f a b x₀ ha hx₀
  have hzc := cand_of_min z hz hzmin
  refine ⟨⟨z, hzc⟩, ?_, fun x => ?_⟩
  · let support (x : Fin n → ℝ) := (Finset.univ : Finset (Fin n)).filter fun i => x i ≠ 0
    have hi : Set.InjOn support {x | Candidate E f a b x} := by
      intro x hx y hy he
      have hz_eq (i : Fin n) : x i = 0 ↔ y i = 0 := by
        have hh : i ∈ support x ↔ i ∈ support y := by rw [he]
        simp [support] at hh
        tauto
      let v := y - x
      have hv : E.mulVec v = 0 := by
        change E.mulVec (y - x) = 0
        rw [Matrix.mulVec_sub, hy.1.1, hx.1.1, sub_self]
      have h1 := hx.2 v hv fun i hi => by simp [v, hi, (hz_eq i).mp hi]
      have h2 := hy.2 v hv fun i hi => by simp [v, hi, (hz_eq i).mpr hi]
      have h3 : linearChange a b y v - linearChange a b x v = 2 * quadratic a v := by
        unfold linearChange quadratic
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp [v]; ring
      have hq : quadratic a v = 0 := by linarith
      funext i
      have ht := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (ha j).le (sq_nonneg (v j)))).mp hq i (Finset.mem_univ i)
      have hv0 : v i = 0 := by
        have hh := (mul_eq_zero.mp ht).resolve_left (ha i).ne'
        nlinarith
      exact (sub_eq_zero.mp hv0).symm
    exact Set.Finite.of_finite_image (Set.toFinite _) hi
  · constructor
    · rintro ⟨hx, hm⟩
      exact ⟨cand_of_min x hx hm, fun y hy => hm y hy.1⟩
    · rintro ⟨hx, hm⟩
      exact ⟨hx.1, fun y hy => (hm z hzc).trans (hzmin y hy)⟩
