import OMAStatements.S_mo_283945

open OMA.S_mo_283945 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_283945.main := by
  classical
  constructor
  · intro ι _ a b K ha z w
    have hroots (v : ℂ) :
        (∏ i, (Polynomial.X - Polynomial.C (a i * v + b i))).roots =
          Finset.univ.val.map (fun i => a i * v + b i) := by
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
        (fun i _ => Polynomial.X_sub_C_ne_zero _))]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [hroots, hroots, Multiset.rel_map]
    apply Multiset.rel_refl_of_refl_on
    intro i _
    rw [dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  · intro P K hK hK' hP h
    constructor
    · obtain ⟨B, hB⟩ : BddAbove ((fun z : ℂ => ‖z‖) '' ↑(P 0).roots.toFinset) :=
        ((P 0).roots.toFinset.finite_toSet.image _).bddAbove
      refine ⟨B / (1 - K), ?_⟩
      intro z hz u hu
      obtain ⟨v, hv, huv⟩ := Multiset.exists_mem_of_rel_of_mem (h z 0) hu
      have hvB : ‖v‖ ≤ B := hB ⟨v, by simpa using hv, rfl⟩
      rw [dist_zero_right] at huv
      have hdist : ‖u‖ ≤ dist u v + ‖v‖ := by
        simpa using dist_triangle u v (0 : ℂ)
      have hstrict := (div_lt_iff₀ (sub_pos.mpr hK')).mp hz
      linarith
    · intro w hw z
      have hw' := (Polynomial.mem_roots (hP w)).mpr hw
      have step (y : ℂ) : ∃ v ∈ (P y).roots, dist v w ≤ K * dist y w := by
        obtain ⟨v, hv, hdist⟩ := Multiset.exists_mem_of_rel_of_mem (h w y) hw'
        exact ⟨v, hv, by simpa only [dist_comm] using hdist⟩
      choose next hn hnext using step
      let x : ℕ → ℂ := Nat.rec z (fun _ y => next y)
      refine ⟨x, rfl, fun n => hn (x n), tendsto_iff_dist_tendsto_zero.mpr ?_⟩
      have bound (n : ℕ) : dist (x n) w ≤ K ^ n * dist z w := by
        induction n with
        | zero => simp [x]
        | succ n ih =>
          calc
            dist (x (n + 1)) w ≤ K * dist (x n) w := hnext (x n)
            _ ≤ K * (K ^ n * dist z w) := mul_le_mul_of_nonneg_left ih hK
            _ = K ^ (n + 1) * dist z w := by rw [pow_succ']; ring
      apply squeeze_zero (fun _ => dist_nonneg) bound
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hK hK').mul_const (dist z w)
