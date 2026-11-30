import OMAStatements.S_mo_352597
import Mathlib

open OMA.S_mo_352597

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem signAt_eq_zero (z : ℝ) : signAt z = 0 ↔ z < 0 := by
  unfold signAt
  split <;> rename_i hz
  · simp [hz]
  · split <;> simp [hz]

private theorem signAt_eq_two (z : ℝ) : signAt z = 2 ↔ 0 < z := by
  unfold signAt
  split <;> rename_i hz
  · have h : ¬ 0 < z := by linarith
    simp [h]
  · by_cases h : 0 < z <;> simp [h]

private theorem measurable_signAt : Measurable signAt := by
  unfold signAt
  exact Measurable.ite (isOpen_lt continuous_id continuous_const).measurableSet measurable_const
    (Measurable.ite (isOpen_lt continuous_const continuous_id).measurableSet measurable_const
      measurable_const)

private theorem measurable_region {n : ℕ} (s : Fin (n + 1) → Fin 3) :
    MeasurableSet (region s) := by
  have hv (j : Fin (n + 1)) : Measurable (fun x : Fin n → ℝ => walkValue x j) := by
    unfold walkValue
    apply Finset.measurable_sum
    intro i hi
    split
    · exact measurable_pi_apply i
    · exact measurable_const
  have he : region s = ⋂ j : Fin (n + 1), {x | signAt (walkValue x j) = s j} := by
    ext x
    simp [region]
  rw [he]
  exact MeasurableSet.iInter fun j =>
    (measurable_signAt.comp (hv j)) (measurableSet_singleton (s j))

theorem OMA.solution : type_of% @OMA.S_mo_352597.main := by
  intro n m
  classical
  let valid := (Finset.univ : Finset (Fin (n + 1) → Fin 3)).filter fun s => ¬ hasCrossings m s
  have hSet : noCrossings (n := n) m = ⋃ s ∈ valid, region s := by
    ext x
    let s := fun j => signAt (walkValue x j)
    have hx : x ∈ noCrossings m ↔ ¬ hasCrossings m s := by
      simp only [noCrossings, Set.mem_ofPred_eq, hasCrossings, s, signAt_eq_zero, signAt_eq_two]
    constructor
    · intro h
      exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.mp h⟩,
        fun _ => rfl⟩
    · intro h
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp h
      have he : s = t := funext hxt
      exact hx.mpr (he.symm ▸ (Finset.mem_filter.mp ht).2)
  have hd : (valid : Set (Fin (n + 1) → Fin 3)).PairwiseDisjoint region := by
    intro s hs t ht hst
    change Disjoint (region s) (region t)
    rw [Set.disjoint_left]
    intro x hx hy
    exact hst (funext fun j => (hx j).symm.trans (hy j))
  rw [hSet, measure_biUnion_finset hd (fun s _ => measurable_region s)]
  rfl
