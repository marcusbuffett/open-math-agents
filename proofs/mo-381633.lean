import OMAStatements.S_mo_381633
import Mathlib

open Finset MeasureTheory ProbabilityTheory OMA.S_mo_381633

theorem OMA.solution : type_of% @OMA.S_mo_381633.main := by
  classical
  intro Ω ι _ μ _ m hm
  have first (k : ℕ) (G : SimpleGraph ι) (hd : ∀ i, (G.neighborSet i).encard ≤ k)
      (hi : iIndep m μ) : GraphDependent m μ k G := by
    refine ⟨hd, fun i => ?_⟩
    have disj : Disjoint ({i} : Set ι) {j | j ≠ i ∧ ¬ G.Adj i j} := by
      simp [Set.disjoint_singleton_left]
    simpa using indep_iSup_of_disjoint hm hi disj
  refine ⟨first, ?_⟩
  constructor
  · rintro ⟨G, hd, hi⟩
    have hAdj (i j : ι) : ¬ G.Adj i j := by
      have hzero : (G.neighborSet i).encard = 0 := nonpos_iff_eq_zero.mp (by simpa using hd i)
      have he : G.neighborSet i = ∅ := Set.encard_eq_zero.mp hzero
      intro h
      have hmem : j ∈ G.neighborSet i := h
      simp [he] at hmem
    apply (iIndep_iff m μ).mpr
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      intro h
      have hrest : ∀ j ∈ s, MeasurableSet[m j] (f j) := fun j hj => h j (mem_insert_of_mem hj)
      let join := ⨆ j ∈ {j | j ≠ i ∧ ¬ G.Adj i j}, m j
      have hjoin : MeasurableSet[join] (⋂ j ∈ s, f j) := by
        apply @Finset.measurableSet_biInter Ω ι join _ s
        intro j hj
        have hmj : m j ≤ join := le_iSup_of_le j (le_iSup_of_le
          ⟨fun he => his (he ▸ hj), hAdj i j⟩ le_rfl)
        exact hmj _ (hrest j hj)
      rw [Finset.set_biInter_insert, Finset.prod_insert his,
        (Indep_iff (m i) join μ).mp (hi i) _ _ (h i (mem_insert_self _ _)) hjoin,
        ih hrest]
  · intro hi
    exact ⟨⊥, first 0 ⊥ (by simp) hi⟩
