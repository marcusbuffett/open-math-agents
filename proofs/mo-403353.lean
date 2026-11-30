import OMAStatements.S_mo_403353

open OMA.S_mo_403353
open scoped BigOperators Pointwise

private theorem bounds {n r : ℕ} {E : Edges r} {w : Fin r → ℕ}
    (h : valid n E w) : r ≤ n + n * n ∧ ∀ v, w v ≤ 2 * n := by
  classical
  obtain ⟨hw, he, hs⟩ := h
  have hsize (e : Finset (Fin r)) (hm : e ∈ E) : 1 ≤ e.card := by
    have htwo := (he e hm e hm).mpr rfl
    rw [Finset.inter_self] at htwo
    omega
  have hdegree (v : Fin r) : degree E v ≤ w v :=
    (le_max_left _ _).trans (hw v)
  have hthree (v : Fin r) : 3 ≤ w v :=
    (le_max_right _ _).trans (hw v)
  have incidences : (∑ v, degree E v) = ∑ e ∈ E, e.card := by
    unfold degree
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    congr 1
    funext e
    simp
  have hsub_edges : (∑ e ∈ E, (e.card - 1)) = (∑ e ∈ E, e.card) - E.card := by
    rw [Finset.sum_tsub_distrib _ hsize]
    simp
  let deficit (v : Fin r) := w v - degree E v
  have hd : (∑ v, deficit v) = (∑ v, w v) - (∑ e ∈ E, e.card) := by
    unfold deficit
    rw [Finset.sum_tsub_distrib _ (fun v _ => hdegree v), incidences]
  have hsum : (∑ e ∈ E, e.card) ≤ ∑ v, w v := by
    rw [← incidences]
    exact Finset.sum_le_sum fun v _ => hdegree v
  have hcard : E.card ≤ ∑ e ∈ E, e.card := by
    simpa using Finset.sum_le_sum hsize
  have heq : n = (∑ v, deficit v) + E.card := by
    rw [hsub_edges] at hs
    rw [hd]
    omega
  let low := Finset.univ.filter fun v : Fin r => degree E v ≤ 1
  let high := Finset.univ.filter fun v : Fin r => ¬degree E v ≤ 1
  have low_card : low.card ≤ n := by
    have hs₁ : low.card ≤ ∑ v ∈ low, deficit v := by
      simpa using Finset.sum_le_sum (s := low) (f := fun _ => 1) (g := deficit)
        (fun v hv => by
          have hd₀ := (Finset.mem_filter.mp hv).2
          have hw₀ := hthree v
          dsimp [deficit]
          omega)
    have hs₂ : (∑ v ∈ low, deficit v) ≤ ∑ v, deficit v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega
  have select_edges (v : Fin r) (hv : v ∈ high) :
      ∃ e ∈ E, ∃ f ∈ E, e ≠ f ∧ v ∈ e ∧ v ∈ f := by
    have htwo : 1 < (E.filter fun e => v ∈ e).card :=
      Nat.lt_of_not_ge (Finset.mem_filter.mp hv).2
    obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp htwo
    exact ⟨e, (Finset.mem_filter.mp he).1, f, (Finset.mem_filter.mp hf).1, hef,
      (Finset.mem_filter.mp he).2, (Finset.mem_filter.mp hf).2⟩
  choose e he₀ f hf₀ hneq hve hvf using fun v : high => select_edges v.val v.property
  have high_card : high.card ≤ E.card * E.card := by
    let pair (v : high) : E × E := (⟨e v, he₀ v⟩, ⟨f v, hf₀ v⟩)
    have inj : Function.Injective pair := by
      intro u v huv
      have h₁ := congrArg (fun p : E × E => p.1.val) huv
      have h₂ := congrArg (fun p : E × E => p.2.val) huv
      change e u = e v at h₁
      change f u = f v at h₂
      apply Subtype.ext
      by_contra hdiff
      have hmem : ({u.val, v.val} : Finset (Fin r)) ⊆ e u ∩ f u := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hve u, hvf u⟩
        · exact Finset.mem_inter.mpr ⟨h₁.symm ▸ hve v, h₂.symm ▸ hvf v⟩
      have ht : 2 ≤ (e u ∩ f u).card := by
        simpa [hdiff] using Finset.card_le_card hmem
      exact hneq u ((he (e u) (he₀ u) (f u) (hf₀ u)).mp ht)
    simpa using Fintype.card_le_of_injective pair inj
  constructor
  · have total : low.card + high.card = r := by
      simpa [low, high] using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun v : Fin r => degree E v ≤ 1))
    have hb : E.card ≤ n := by omega
    have hc : E.card * E.card ≤ n * n := Nat.mul_le_mul hb hb
    omega
  · intro v
    have hv₁ : deficit v ≤ ∑ u, deficit u :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (deficit i)) (Finset.mem_univ v)
    have hv₂ : degree E v ≤ E.card := Finset.card_filter_le _ _
    rw [hd] at heq hv₁
    dsimp [deficit] at hv₁
    have hw' := hdegree v
    omega

theorem OMA.solution : type_of% @OMA.S_mo_403353.main := by
  intro n
  classical
  let finiteLabel (r : ℕ) : Labeled n r ≃ Bounded n r :=
    { toFun := fun x =>
        ⟨⟨x.val.1, fun v => ⟨x.val.2 v, Nat.lt_succ_of_le ((bounds x.property).2 v)⟩⟩, x.property⟩
      invFun := fun x => ⟨⟨x.val.1, fun v => (x.val.2 v).val⟩, x.property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext (Prod.ext rfl (funext fun v => Fin.ext rfl)) }
  let boundedQuot (r : ℕ) : classes n r ≃ boundedClasses n r :=
    Quot.congr (finiteLabel r) (fun _ _ => Iff.rfl)
  have max_r (r : ℕ) (g : classes n r) : r ≤ n + n * n := by
    induction g using Quot.inductionOn with
    | _ x => exact (bounds x.property).1
  constructor
  · refine ⟨⟨fun x => ⟨⟨x.1, Nat.lt_succ_of_le (max_r x.1 x.2)⟩, boundedQuot x.1 x.2⟩,
      fun x => ⟨x.1.val, (boundedQuot x.1.val).symm x.2⟩, ?_, ?_⟩⟩
    · intro x
      simp
    · intro x
      apply Sigma.ext
      · apply Fin.ext
        rfl
      · exact heq_of_eq ((boundedQuot x.1.val).apply_symm_apply x.2)
  · intro r
    unfold boundedClasses
    infer_instance
