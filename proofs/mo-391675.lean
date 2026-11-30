import OMAStatements.S_mo_391675

open OMA.S_mo_391675 Set

theorem OMA.solution : type_of% @OMA.S_mo_391675.main := by
  intro E _ _ M
  have : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ E)))
  have hsep (S : Set (WeakDual ℝ E)) (hS : Convex ℝ S) {f : WeakDual ℝ E}
      (hf : f ∉ closure S) : ∃ (x : E) (r : ℝ), (∀ g ∈ S, g x < r) ∧ r < f x := by
    obtain ⟨L, r, hr, hL⟩ :=
      geometric_hahn_banach_closed_point hS.closure isClosed_closure hf
    obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) L
    subst L
    exact ⟨x, r, fun g hg => hr g (subset_closure hg), hL⟩
  have closedHalf (x : E) (r : ℝ) : IsClosed {g : WeakDual ℝ E | g x ≤ r} :=
    isClosed_le (WeakDual.eval_continuous x) continuous_const
  constructor
  · constructor
    · intro hd x hx
      let S : Set (WeakDual ℝ E) := {f | f x = 0}
      have hc : IsClosed S := isClosed_eq (WeakDual.eval_continuous x) continuous_const
      obtain ⟨g, _, hg⟩ := exists_dual_vector'' ℝ x
      have hm : (StrongDual.toWeakDual g : WeakDual ℝ E) ∈ closure (M : Set (WeakDual ℝ E)) :=
        hd _
      have he := closure_minimal (fun f hf => hx f hf) hc hm
      change g x = 0 at he
      exact norm_eq_zero.mp (hg.symm.trans he)
    · intro h f
      by_contra hf
      obtain ⟨x, r, hr, hrf⟩ := hsep _ M.convex hf
      have hr0 : 0 < r := hr 0 M.zero_mem
      have hz (g : WeakDual ℝ E) (hg : g ∈ M) : g x = 0 := by
        by_contra hn
        have hh := hr ((r / g x) • g) (M.smul_mem _ hg)
        change r / g x * g x < r at hh
        rw [div_mul_cancel₀ _ hn] at hh
        exact (lt_irrefl r) hh
      simp [h x hz] at hrf
      exact hr0.not_gt hrf
  · let S : Set (WeakDual ℝ E) := (M : Set (WeakDual ℝ E)) ∩ dualBall E
    have hball : Convex ℝ (dualBall E) :=
      (convex_closedBall (0 : StrongDual ℝ E) 1).linear_preimage WeakDual.toStrongDual.toLinearMap
    have hclosed : IsClosed (dualBall E) := WeakDual.isClosed_closedBall 0 1
    change (closure S = dualBall E) ↔ _
    constructor
    · intro h x r hr
      by_contra! hn
      obtain ⟨g, hg, hx⟩ := exists_dual_vector'' ℝ x
      have hgb : StrongDual.toWeakDual g ∈ dualBall E := by
        simpa [dualBall, Metric.mem_closedBall, dist_zero_right] using hg
      rw [← h] at hgb
      have hh := closure_minimal (fun f hf => hn f hf) (closedHalf x r) hgb
      change g x ≤ r at hh
      rw [hx] at hh
      exact hr.not_ge hh
    · intro h
      apply Subset.antisymm (closure_minimal inter_subset_right hclosed)
      intro g hg
      by_contra hn
      obtain ⟨x, r, hr, hx⟩ := hsep S (M.convex.inter hball) hn
      have hnorm : ‖WeakDual.toStrongDual g‖ ≤ 1 := by
        simpa [dualBall, Metric.mem_closedBall, dist_zero_right] using hg
      have he : g x ≤ ‖x‖ := calc
        _ ≤ |g x| := le_abs_self _
        _ ≤ ‖WeakDual.toStrongDual g‖ * ‖x‖ := (WeakDual.toStrongDual g).le_opNorm x
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)
      obtain ⟨f, hf, hfx⟩ := h x r (hx.trans_le he)
      exact (hr f hf).not_gt hfx
