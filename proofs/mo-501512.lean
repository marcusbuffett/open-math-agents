import OMAStatements.S_mo_501512

open OMA.S_mo_501512
open scoped BigOperators

open OnePoint Filter Finset
open scoped Topology

private theorem cutoff {S M : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace M] [DiscreteTopology M] [Zero M] {x : ℕ → S → M}
    (hx : NullSection x) : ∃ N : ℕ, ∀ n ≥ N, ∀ s, x n s = 0 := by
  let F (p : S × OnePoint ℕ) := p.2.elim (0 : M) (fun n => x n p.1)
  have hF : Continuous F := hx
  have he :
      ∀ᶠ z : OnePoint ℕ in 𝓝 ∞, ∀ s : S, F (s, z) = 0 := by
    have hs (s : S) (_ : s ∈ (Set.univ : Set S)) :
        ∀ᶠ p : OnePoint ℕ × S in 𝓝 (∞, s), F (p.2, p.1) = 0 := by
      have hh : ContinuousAt (fun p : OnePoint ℕ × S => F (p.2, p.1)) (∞, s) :=
        (hF.comp continuous_swap).continuousAt
      exact hh (isOpen_discrete ({0} : Set M) |>.mem_nhds (by simp [F]))
    exact (isCompact_univ.eventually_forall_of_forall_eventually hs).mono fun _ h s =>
      h s trivial
  have ht : Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 ∞) := by
    simpa [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using
      (tendsto_coe_infty (X := ℕ))
  exact eventually_atTop.mp (ht.eventually he)

private theorem continuous_coord {S M : Type*} [TopologicalSpace S]
    [TopologicalSpace M] [Zero M] {x : ℕ → S → M} (hx : NullSection x) (n : ℕ) :
    Continuous (x n) := by
  have he : Continuous (fun s : S => (s, (n : OnePoint ℕ))) := continuous_id.prodMk continuous_const
  exact hx.comp he

private theorem continuous_sum {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]
    [DiscreteTopology M] [AddCommGroup M] {x : ℕ → S → M}
    (hc : ∀ n, Continuous (x n)) {N : ℕ} (hN : ∀ n ≥ N, ∀ s, x n s = 0) :
    NullSection x := by
  classical
  let : ContinuousAdd M := ⟨continuous_of_discreteTopology⟩
  let w (n : ℕ) (p : S × OnePoint ℕ) :=
    if p.2 = (n : OnePoint ℕ) then x n p.1 else 0
  have hw (n : ℕ) : Continuous (w n) := by
    have ho : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      simpa using isOpenMap_coe ({n} : Set ℕ) (isOpen_discrete _)
    have hcl : IsClopen {p : S × OnePoint ℕ | p.2 = (n : OnePoint ℕ)} :=
      ⟨isClosed_singleton.preimage continuous_snd, ho.preimage continuous_snd⟩
    exact (hc n |>.comp continuous_fst).piecewise
      (by
        intro p hp
        change p ∈ frontier ({p : S × OnePoint ℕ | p.2 = (n : OnePoint ℕ)} : Set _) at hp
        rw [hcl.frontier_eq] at hp
        exact hp.elim) continuous_const
  have hsum : Continuous (fun p => ∑ n ∈ range N, w n p) :=
    continuous_finsetSum _ fun n _ => hw n
  unfold NullSection
  convert hsum using 1
  funext p
  rcases p with ⟨s, z⟩
  induction z using OnePoint.rec with
  | infty => simp [w]
  | coe k =>
    simp only [OnePoint.elim_some, w, OnePoint.coe_eq_coe]
    rw [sum_ite_eq]
    split_ifs with hk
    · rfl
    · exact hN k (by simpa using hk) s

theorem OMA.solution : type_of% @OMA.S_mo_501512.main := by
  intro R M S _ _ _ _ _ _ _ a x hx
  obtain ⟨N, hN⟩ := cutoff hx
  let y (n : ℕ) (s : S) : M := ∑ i ∈ range N, (a ^ i) • x (n+i) s
  have hy0 (n : ℕ) (hn : N ≤ n) (s : S) : y n s = 0 := by
    exact sum_eq_zero fun i _ => by rw [hN _ (by omega), smul_zero]
  have hyc (n : ℕ) : Continuous (y n) := by
    let : ContinuousAdd M := ⟨continuous_of_discreteTopology⟩
    apply continuous_finsetSum
    intro i _
    exact (continuous_of_discreteTopology (f := fun m : M => (a ^ i) • m)).comp
      (continuous_coord hx (n+i))
  have hyeq (n : ℕ) (s : S) : y n s - a • y (n+1) s = x n s := by
    apply sub_eq_iff_eq_add.mpr
    have he : ∑ i ∈ range (N+1), a^i • x (n+i) s = y n s := by
      rw [sum_range_succ, hN _ (by omega), smul_zero, add_zero]
    rw [← he, sum_range_succ', pow_zero, one_smul, Nat.add_zero, add_comm,
      add_right_inj, smul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_succ', mul_smul]
    rw [show n + (i + 1) = n + 1 + i by omega]
  refine ⟨y, ⟨continuous_sum hyc hy0, hyeq⟩, ?_⟩
  rintro g ⟨hg, hgeq⟩
  obtain ⟨K, hK⟩ := cutoff hg
  have aux (j n : ℕ) (hn : max N K ≤ n + j) (s : S) : g n s = y n s := by
    induction j generalizing n with
    | zero =>
      rw [hK _ (by omega), hy0 _ (by omega)]
    | succ j ih =>
      have he := ih (n+1) (by omega)
      have h := (hgeq n s).trans (hyeq n s).symm
      rw [he] at h
      exact sub_left_inj.mp h
  funext n s
  exact aux (max N K) n (by omega) s
