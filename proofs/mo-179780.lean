import OMAStatements.S_mo_179780

open Set Filter OnePoint
open scoped OnePoint Topology

theorem OMA.solution : type_of% @OMA.S_mo_179780.main := by
  classical
  intro slice _ _ f
  let X : Type := Σ n, StoneCech (slice n)
  constructor
  · rintro ⟨⟨C, hC, hbound⟩, htail⟩
    let b (n : ℕ) (x : slice n) : Metric.closedBall (0 : ℂ) C :=
      ⟨f ⟨n, x⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hbound ⟨n, x⟩⟩
    let ext (n : ℕ) (z : StoneCech (slice n)) : ℂ :=
      (stoneCechExtend (continuous_of_discreteTopology : Continuous (b n)) z).val
    have hcont (n : ℕ) : Continuous (ext n) :=
      continuous_subtype_val.comp (continuous_stoneCechExtend _)
    have hex (n : ℕ) (x : slice n) : ext n (stoneCechUnit x) = f ⟨n, x⟩ := by
      simp [ext, b]
    let F : OnePoint X → ℂ := fun p => p.elim 0 (fun q : X => ext q.1 q.2)
    have hc : Continuous F := by
      rw [continuous_iff_continuousAt]
      intro p
      induction p using OnePoint.rec with
      | infty =>
        rw [OnePoint.continuousAt_infty]
        intro U hU
        obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.mp hU
        obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
        let K : Set X := (Set.Iio N).sigma (fun _ => Set.univ)
        have hk : IsCompact K :=
          Set.isCompact_sigma (Set.finite_Iio N) fun _ _ => isCompact_univ
        refine ⟨K, hk.isClosed, hk, ?_⟩
        rintro ⟨n, z⟩ h
        have hn : N ≤ n := by simpa [K] using h
        have hz : ‖ext n z‖ ≤ ε / 2 := by
          exact denseRange_stoneCechUnit.induction_on z
            (isClosed_le (hcont n).norm continuous_const)
            (fun x => by rw [hex]; exact (hN n hn x).le)
        apply hU
        simpa [F, Metric.mem_ball, dist_zero_right] using hz.trans_lt (half_lt_self hε)
      | coe p =>
        rw [OnePoint.continuousAt_coe]
        exact (continuous_sigma (fun n => hcont n)).continuousAt
    refine ⟨⟨F, hc⟩, ⟨rfl, hex⟩, ?_⟩
    intro G hG
    ext p
    induction p using OnePoint.rec with
    | infty => exact hG.1
    | coe p =>
      obtain ⟨n, z⟩ := p
      have h1 : Continuous (fun z : StoneCech (slice n) =>
          G (↑(⟨n, z⟩ : X))) :=
        G.continuous.comp (continuous_coe.comp continuous_sigmaMk)
      exact congrFun (stoneCech_hom_ext h1 (hcont n)
        (funext fun x => (hG.2 n x).trans (hex n x).symm)) z
  · rintro ⟨F, ⟨hzero, hext⟩, _⟩
    constructor
    · obtain ⟨C, hC⟩ := (isCompact_range F.continuous.norm).bddAbove
      let C' := max C 0
      refine ⟨C', le_max_right _ _, ?_⟩
      rintro ⟨n, x⟩
      rw [← hext n x]
      exact (hC ⟨_, rfl⟩).trans (le_max_left _ _)
    · intro ε hε
      obtain ⟨K, -, hk, hK⟩ := OnePoint.continuousAt_infty.mp F.continuous.continuousAt
        (Metric.ball 0 ε) (by rw [hzero]; exact Metric.ball_mem_nhds 0 hε)
      have hp : Continuous (Sigma.fst : X → ℕ) := continuous_sigma fun _ => continuous_const
      obtain ⟨N, hN⟩ := (hk.image hp).bddAbove
      refine ⟨N + 1, fun n hn x => ?_⟩
      have hout : (⟨n, stoneCechUnit x⟩ : X) ∉ K := fun hk' => by
        have hh : n ≤ N := hN ⟨_, hk', rfl⟩
        omega
      have hmem := hK hout
      simpa only [Function.comp_apply, hext, Metric.mem_ball, dist_zero_right] using hmem
