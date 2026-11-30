import OMAStatements.S_mo_508328

open OMA.S_mo_508328 Set Filter Topology SimpleGraph

private theorem finite_ball {V : Type} (G : SimpleGraph V) [G.LocallyFinite]
    (k : ℕ) (u : V) : {v | G.edist u v ≤ (k : ℕ∞)}.Finite := by
  classical
  induction k generalizing u with
  | zero =>
    have heq : {v | G.edist u v ≤ ((0 : ℕ) : ℕ∞)} = {u} := by
      ext v
      simp only [Nat.cast_zero, Set.mem_ofPred_eq, le_zero_iff, Set.mem_singleton_iff]
      exact G.edist_eq_zero_iff.trans eq_comm
    rw [heq]
    exact finite_singleton u
  | succ k ih =>
    refine ((finite_singleton u).union
      ((Set.toFinite (G.neighborSet u)).biUnion fun v _ => ih v)).subset ?_
    intro v hv
    have hv' : G.edist u v ≤ (k.succ : ℕ∞) := hv
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hv')
    have hlen : p.length ≤ k.succ := by exact_mod_cast hp.le.trans hv'
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ w _ h q =>
      right
      refine mem_iUnion₂.mpr ⟨w, h, ?_⟩
      have hq : q.length ≤ k := by simpa using hlen
      exact q.edist_le.trans (by exact_mod_cast hq)

private theorem tail_avoids {V : Type} {G : SimpleGraph V} (r : Ray G) {K : Set V}
    (hK : K.Finite) : ∀ᶠ n in atTop, r.val n ∉ K := by
  obtain ⟨N, hN⟩ := (hK.preimage r.property.1.injOn).bddAbove
  exact eventually_atTop.mpr ⟨N + 1, fun n hn hm => (Nat.not_succ_le_self N) (hn.trans (hN hm))⟩

private theorem tail_from {V : Type} {G : SimpleGraph V} (r : Ray G) {K : Finset V}
    {C : G.ComponentCompl K} {N : ℕ} (hN : r.val N ∈ C)
    (hAvoid : ∀ n ≥ N, r.val n ∉ (K : Set V)) :
    ∀ n ≥ N, r.val n ∈ C := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hN
  | succ n hn ih =>
    exact ComponentCompl.mem_of_adj _ _ ih (hAvoid _ (hn.trans (Nat.le_succ _))) (r.property.2 n)

private theorem tail_exists {V : Type} {G : SimpleGraph V} (r : Ray G) (K : Finset V) :
    ∃ C : G.ComponentCompl K, r ∈ Tail G K C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tail_avoids r K.finite_toSet)
  exact ⟨G.componentComplMk (hN N le_rfl), eventually_atTop.mpr
    ⟨N, tail_from r (G.componentComplMk_mem (hN N le_rfl)) hN⟩⟩

private theorem tail_unique {V : Type} {G : SimpleGraph V} {r : Ray G} {K : Finset V}
    {C D : G.ComponentCompl K} (hC : r ∈ Tail G K C) (hD : r ∈ Tail G K D) :
    C = D := by
  obtain ⟨n, hnC, hnD⟩ := (hC.and hD).exists
  obtain ⟨hc, hec⟩ := hnC
  obtain ⟨hd, hed⟩ := hnD
  exact hec.symm.trans hed

private theorem end_equiv {V : Type} (G : SimpleGraph V) : Equivalence (SameEnd G) where
  refl r K := let ⟨C, hC⟩ := tail_exists r K; ⟨C, hC, hC⟩
  symm h K := let ⟨C, hr, hs⟩ := h K; ⟨C, hs, hr⟩
  trans h₁ h₂ K := by
    obtain ⟨C, hr, hs⟩ := h₁ K
    obtain ⟨D, hs', ht⟩ := h₂ K
    exact ⟨C, hr, (tail_unique hs hs').symm ▸ ht⟩

private theorem distance_equiv {V : Type} (G : SimpleGraph V) :
    Equivalence (BoundedDistance G) where
  refl r := ⟨0, fun i => ⟨i, by simp⟩, fun i => ⟨i, by simp⟩⟩
  symm := fun ⟨k, h₁, h₂⟩ => ⟨k, h₂, h₁⟩
  trans := by
    rintro r s t ⟨k, hrs, hsr⟩ ⟨l, hst, hts⟩
    refine ⟨k + l, ?_, ?_⟩
    · intro i
      obtain ⟨j, hij⟩ := hrs i
      obtain ⟨m, hjm⟩ := hst j
      exact ⟨m, G.edist_triangle.trans (by simpa using add_le_add hij hjm)⟩
    · intro m
      obtain ⟨j, hmj⟩ := hts m
      obtain ⟨i, hji⟩ := hsr j
      exact ⟨i, G.edist_triangle.trans (by simpa [add_comm] using add_le_add hmj hji)⟩

private theorem walk_stays {V : Type} {G : SimpleGraph V} {u v : V} {K : Finset V}
    (p : G.Walk u v) {C : G.ComponentCompl K}
    (hu : u ∈ C) (hp : ∀ w ∈ p.support, w ∉ (K : Set V)) : v ∈ C := by
  induction p with
  | nil => exact hu
  | @cons u w v h p ih =>
    refine ih (ComponentCompl.mem_of_adj u w hu (hp _ ?_) h) (fun x hx => hp x ?_)
    · simp [Walk.support_cons]
    · exact List.mem_cons_of_mem _ hx

private theorem sameEnd_of_boundedDistance {V : Type} {G : SimpleGraph V} [G.LocallyFinite]
    {r s : Ray G} (h : BoundedDistance G r s) : SameEnd G r s := by
  classical
  obtain ⟨k, hrs, _⟩ := h
  intro K
  obtain ⟨C, hC⟩ := tail_exists r K
  obtain ⟨D, hD⟩ := tail_exists s K
  let S : Set V := ⋃ w ∈ (K : Set V), {u | G.edist w u ≤ (k : ℕ∞)}
  have hS : S.Finite := K.finite_toSet.biUnion fun w _ => finite_ball G k w
  obtain ⟨N, hN⟩ := eventually_atTop.mp hD
  let T : Set V := ⋃ j ∈ Set.Iio N, {u | G.edist (s.val j) u ≤ (k : ℕ∞)}
  have hT : T.Finite := (Set.finite_Iio N).biUnion fun j _ => finite_ball G k (s.val j)
  obtain ⟨i, hCi, hi⟩ := (hC.and (tail_avoids r (hS.union hT))).exists
  obtain ⟨j, hj⟩ := hrs i
  have hjN : N ≤ j := by
    by_contra! hlt
    have hji : G.edist (s.val j) (r.val i) ≤ (k : ℕ∞) := by rwa [G.edist_comm]
    exact hi (Or.inr (mem_iUnion₂.mpr ⟨j, hlt, hji⟩))
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hj)
  have hpK (w : V) (hw : w ∈ p.support) : w ∉ (K : Set V) := by
    intro hK
    apply hi
    left
    refine mem_iUnion₂.mpr ⟨w, hK, ?_⟩
    change G.edist w (r.val i) ≤ (k : ℕ∞)
    rw [G.edist_comm]
    have hlen : ((p.takeUntil w hw).length : ℕ∞) ≤ p.length := by
      exact_mod_cast p.length_takeUntil_le_length hw
    exact (p.takeUntil w hw).edist_le.trans (hlen.trans (hp.le.trans hj))
  have hCd : s.val j ∈ C := walk_stays p hCi hpK
  have hDd := hN j hjN
  have hCD : C = D := by
    obtain ⟨hc, hec⟩ := hCd
    obtain ⟨hd, hed⟩ := hDd
    exact hec.symm.trans hed
  exact ⟨C, hC, hCD.symm ▸ hD⟩

private theorem geodesic_tail_open {V : Type} (G : SimpleGraph V)
    (K : Finset V) (C : G.ComponentCompl K) :
    @IsOpen (GeodesicRay G) (TopologicalSpace.induced Subtype.val (Pointwise G))
      (Subtype.val ⁻¹' Tail G K C) := by
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  let : TopologicalSpace (Ray G) := Pointwise G
  let : TopologicalSpace (GeodesicRay G) := TopologicalSpace.induced Subtype.val (Pointwise G)
  apply isOpen_iff_forall_mem_open.mpr
  intro r hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  let d (v : V) := (G.edist (r.val.val 0) v).toNat
  obtain ⟨M, hM⟩ := (K.finite_toSet.image d).bddAbove
  let L := max N (M + 1)
  let E := {s : GeodesicRay G | s.val.val 0 = r.val.val 0 ∧ s.val.val L = r.val.val L}
  have hcoord (n : ℕ) : Continuous (fun s : GeodesicRay G => s.val.val n) :=
    (continuous_apply n).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hE : IsOpen E :=
    ((isOpen_discrete {r.val.val 0}).preimage (hcoord 0)).inter
      ((isOpen_discrete {r.val.val L}).preimage (hcoord L))
  refine ⟨E, ?_, hE, rfl, rfl⟩
  rintro s ⟨hs0, hsL⟩
  apply eventually_atTop.mpr
  refine ⟨L, tail_from s.val (hsL ▸ hN L (le_max_left _ _)) ?_⟩
  intro n hn hmem
  have hnM : n ≤ M := by
    have hh : d (s.val.val n) ≤ M := hM ⟨s.val.val n, hmem, rfl⟩
    simpa [d, ← hs0, s.property n] using hh
  omega

theorem OMA.solution : type_of% @OMA.S_mo_508328.main := by
  intro V G _
  refine ⟨distance_equiv G, end_equiv G, ?_, ?_⟩
  · let p : Quot (BoundedDistance G) → Quot (SameEnd G) :=
      Quot.map id (fun _ _ h => sameEnd_of_boundedDistance (G := G) h)
    refine ⟨p, fun _ => rfl, ?_, ?_⟩
    · refine Quot.ind (fun r => ⟨toFiber G r, rfl⟩)
    · apply continuous_coinduced_dom.mpr
      apply continuous_generateFrom_iff.mpr
      rintro U ⟨K, C, rfl⟩
      have hEq : (p ∘ toFiber G) ⁻¹' (toEnd G '' Tail G K C) = Tail G K C := by
        ext r
        constructor
        · rintro ⟨s, hs, hsr⟩
          have hSame := (end_equiv G).eqvGen_iff.mp (Quot.eqvGen_exact hsr)
          obtain ⟨D, hD, hr⟩ := hSame K
          exact (tail_unique hs hD).symm ▸ hr
        · intro hr
          exact ⟨r, hr, rfl⟩
      rw [hEq]
      have hOpen : IsOpen[TopologicalSpace.generateFrom {U | ∃ K C, U = Tail G K C}]
          (Tail G K C) := TopologicalSpace.isOpen_generateFrom_of_mem ⟨K, C, rfl⟩
      exact hOpen.mono inf_le_right
  · rw [induced_inf]
    apply inf_eq_left.mpr
    apply continuous_iff_le_induced.mp
    apply continuous_generateFrom_iff.mpr
    rintro U ⟨K, C, rfl⟩
    exact geodesic_tail_open G K C
