import OMAStatements.S_mo_28098

open scoped BigOperators Topology
open Filter Polynomial
open OMA.S_mo_28098

theorem OMA.solution : type_of% @OMA.S_mo_28098.main := by
  intro m q a l u
  let K := Set.Icc l u
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact K)
  let h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hh (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v : C(K, ℂ) := ⟨fun t => ((t : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
  let z (n : ℕ) : C(K, ℂ) :=
    ⟨fun t => (planeWave (h n) t - 1) / (Complex.I * (h n : ℂ)), by
      unfold planeWave
      fun_prop⟩
  have hnorm (n : ℕ) : ‖Complex.I * (h n : ℂ)‖ = h n := by
    simp [Real.norm_eq_abs, abs_of_pos (hh n)]
  have hz : Tendsto z atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun n => h n * ‖v‖ ^ 2)
    · have hprod : Tendsto (fun n => h n * ‖v‖) atTop (𝓝 0) := by
        simpa using hlim.mul_const ‖v‖
      filter_upwards [hprod.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
      have hn' : h n * ‖v‖ ≤ 1 := hn.le
      have hne : Complex.I * (h n : ℂ) ≠ 0 := by
        apply norm_pos_iff.mp
        rw [hnorm]
        exact hh n
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      have htv := v.norm_coe_le_norm t
      have hnt : ‖Complex.I * (h n : ℂ) * v t‖ = h n * ‖v t‖ := by
        rw [Complex.norm_mul, hnorm]
      have hbound : ‖Complex.I * (h n : ℂ) * v t‖ ≤ 1 := by
        rw [hnt]
        exact (mul_le_mul_of_nonneg_left htv (hh n).le).trans hn'
      change ‖(Complex.exp (Complex.I * (h n : ℂ) * v t) - 1) /
        (Complex.I * (h n : ℂ)) - v t‖ ≤ _
      rw [div_sub' hne, norm_div, hnorm]
      apply (div_le_iff₀ (hh n)).mpr
      calc
        _ ≤ ‖Complex.I * (h n : ℂ) * v t‖ ^ 2 :=
          Complex.norm_exp_sub_one_sub_id_le hbound
        _ ≤ h n * ‖v‖ ^ 2 * h n := by
          rw [hnt, mul_pow]
          calc
            (h n)^2 * ‖v t‖^2 ≤ (h n)^2 * ‖v‖^2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htv 2) (sq_nonneg _)
            _ = _ := by ring
    · simpa using hlim.mul_const (‖v‖ ^ 2)
  let b (k : Fin m) : C(K, ℂ) := ⟨fun t => planeWave (a k) t, by
    unfold planeWave
    fun_prop⟩
  let ev (k : Fin m) (g : C(K, ℂ)) : C(K, ℂ) :=
    (q k).eval₂ (algebraMap ℂ C(K, ℂ)) g
  have hev (k : Fin m) (g : C(K, ℂ)) (t : K) : ev k g t = (q k).eval (g t) := by
    simp [ev, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum]
  have hve (k : Fin m) : Continuous (ev k) := by
    unfold ev
    rw [show (fun g : C(K, ℂ) => (q k).eval₂ (algebraMap ℂ C(K, ℂ)) g) =
        fun g => ∑ j ∈ (q k).support, algebraMap ℂ C(K, ℂ) ((q k).coeff j) * g ^ j by
      ext g t
      simp [Polynomial.eval₂_eq_sum, Polynomial.sum]]
    fun_prop
  have htotal : Tendsto (fun n => ∑ k, ev k (z n) * b k) atTop (𝓝 (∑ k, ev k v * b k)) :=
    tendsto_finsetSum _ fun k _ => ((hve k).tendsto _ |>.comp hz).mul_const _
  let P (n : ℕ) (k : Fin m) := (q k).comp (C (1 / (Complex.I * (h n : ℂ))) * (X - C 1))
  have hP (n : ℕ) (k : Fin m) : (P n k).natDegree ≤ (q k).natDegree := by
    have hd : (C (1 / (Complex.I * (h n : ℂ))) * (X - C 1)).natDegree ≤ 1 :=
      natDegree_mul_le_of_le (by rw [natDegree_C]) (natDegree_X_sub_C_le 1)
    exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left (q k).natDegree hd)
  have key (n : ℕ) (k : Fin m) (t : K) :
      ev k (z n) t * b k t =
        ∑ j : Fin ((q k).natDegree + 1),
          (P n k).coeff j * planeWave (a k + (j.val : ℝ) / ((n : ℝ) + 1)) t := by
    have heval : (P n k).eval (planeWave (h n) t) = (q k).eval (z n t) := by
      simp [P, eval_comp, z, div_eq_mul_inv, mul_comm]
    rw [hev, ← heval, eval_eq_sum_range' (Nat.lt_succ_of_le (hP n k)), ← Fin.sum_univ_eq_sum_range,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc]
    congr 1
    change planeWave (h n) t ^ j.val * planeWave (a k) t = _
    rw [planeWave, ← Complex.exp_nat_mul, planeWave, ← Complex.exp_add, planeWave]
    congr 1
    dsimp [h]
    push_cast
    ring
  let c (n : ℕ) (k : Fin m) (j : Fin ((q k).natDegree + 1)) := (P n k).coeff j
  let s (n : ℕ) (t : ℝ) := ∑ k, ∑ j : Fin ((q k).natDegree + 1),
    c n k j * planeWave (a k + (j.val : ℝ) / ((n : ℝ) + 1)) t
  have hs : TendstoUniformlyOn s (amplitude q a) atTop K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have huni := ContinuousMap.tendsto_iff_tendstoUniformly.mp htotal
    convert huni using 1
    · ext n t
      simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply]
      exact Finset.sum_congr rfl fun k _ => (key n k t).symm
    · ext t
      simp [amplitude, hev, v, b]
  refine ⟨⟨c, hs⟩, ?_⟩
  intro E hE A hA D hEST B hB hsmall t ht
  let C := A ^ D
  have hC : 0 ≤ C := pow_nonneg hA _
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hs δ hδ).exists
  have bound (u : ℝ) (hu : u ∈ K) : ‖amplitude q a u - s n u‖ ≤ δ :=
    by simpa only [dist_eq_norm] using (hn u hu).le
  have hsum (u : ℝ) :
      (∑ i : (k : Fin m) × Fin ((q k).natDegree + 1),
        c n i.1 i.2 * planeWave (a i.1 + (i.2.val : ℝ) / ((n : ℝ) + 1)) u) = s n u := by
    simpa [s] using
      (Finset.sum_sigma' (s := (Finset.univ : Finset (Fin m)))
        (t := fun k => (Finset.univ : Finset (Fin ((q k).natDegree + 1))))
        (f := fun k j => c n k j * planeWave (a k + (j.val : ℝ) / ((n : ℝ) + 1)) u)).symm
  have happrox : ‖s n t‖ ≤ C * (B + δ) := by
    have hb := hEST (fun i => c n i.1 i.2)
      (fun i => a i.1 + (i.2.val : ℝ) / ((n : ℝ) + 1)) (B + δ)
      (add_nonneg hB hδ.le)
    rw [← hsum]
    apply hb _ t ht
    intro u hu
    rw [hsum]
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hsmall u hu) (by
      simpa [norm_sub_rev] using bound u (hE hu)))
  calc
    ‖amplitude q a t‖ ≤ ‖s n t‖ + ‖amplitude q a t - s n t‖ := norm_le_norm_add_norm_sub' _ _
    _ ≤ C * (B + δ) + δ := add_le_add happrox (bound t ht)
    _ = A ^ D * B + ε := by
      have hd : δ * (C + 1) = ε := div_mul_cancel₀ _ (by linarith)
      change C * (B + δ) + δ = C * B + ε
      linarith only [hd]
