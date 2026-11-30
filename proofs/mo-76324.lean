import OMAStatements.S_mo_76324
import Mathlib

open MeasureTheory Set OMA.S_mo_76324

theorem OMA.solution : type_of% @OMA.S_mo_76324.main := by
  intro μ _ _ c a hsym
  have hρ : Continuous (reflection c) := by
    unfold reflection
    fun_prop
  have hfix : reflection c c = c := by
    unfold reflection
    congr 1 <;> ring
  have hd (u : ℝ × ℝ) : Continuous (fun x => squaredDistance x u) := by
    unfold squaredDistance
    fun_prop
  have reflect_measure (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
      μ (reflection c ⁻¹' S) = μ S := by
    rw [← Measure.map_apply hρ.measurable hS, hsym]
  have balance (x u v : ℝ × ℝ) :
      squaredDistance x u - squaredDistance x v +
        (squaredDistance (reflection c x) u - squaredDistance (reflection c x) v) =
        2 * (squaredDistance c u - squaredDistance c v) := by
    unfold squaredDistance reflection
    dsimp
    ring
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
      (fun i => squaredDistance c (a i)) Finset.univ_nonempty
    refine ⟨i, fun j => ?_⟩
    let A := {x | squaredDistance x (a i) ≤ squaredDistance x (a j)}
    let B := reflection c ⁻¹' A
    have hA : MeasurableSet A := (isClosed_le (hd _) (hd _)).measurableSet
    have hcover : A ∪ B = univ := by
      apply eq_univ_of_forall
      intro x
      change squaredDistance x (a i) ≤ squaredDistance x (a j) ∨
        squaredDistance (reflection c x) (a i) ≤ squaredDistance (reflection c x) (a j)
      have h := hi j (Finset.mem_univ j)
      by_contra! hc
      linarith [balance x (a i) (a j)]
    have hle := measure_union_le (μ := μ) A B
    rw [hcover, measure_univ, reflect_measure A hA, ← two_mul, mul_comm] at hle
    exact (ENNReal.div_le_iff (by norm_num) (by simp)).2 hle
  · intro i hi j hj
    let A := {x | squaredDistance x (a i) < squaredDistance x (a j)}
    let B := reflection c ⁻¹' A
    have hA : IsOpen A := isOpen_lt (hd _) (hd _)
    have hB : IsOpen B := hA.preimage hρ
    have hcover : A ∪ B = univ := by
      apply eq_univ_of_forall
      intro x
      change squaredDistance x (a i) < squaredDistance x (a j) ∨
        squaredDistance (reflection c x) (a i) < squaredDistance (reflection c x) (a j)
      by_contra! hc
      linarith [balance x (a i) (a j), hi j hj]
    have hpos : 0 < μ (A ∩ B) :=
      (hA.inter hB).measure_pos μ ⟨c, hi j hj, by
        change reflection c c ∈ A
        rw [hfix]
        exact hi j hj⟩
    have hadd := measure_union_add_inter A hB.measurableSet (μ := μ)
    rw [hcover, measure_univ, reflect_measure A hA.measurableSet, ← two_mul, mul_comm] at hadd
    apply (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by simp))).2
    rw [← hadd]
    exact ENNReal.lt_add_right (by simp) hpos.ne'
