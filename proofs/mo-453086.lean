import OMAStatements.S_mo_453086
import Mathlib

open OMA.S_mo_453086 Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_453086.main := by
  classical
  intro I J _ _ _ p q hp hq hp1 hq1
  let S := I × J
  have hne : (Plans p q).Nonempty := by
    refine ⟨fun i j ↦ p i * q j, fun i j ↦ mul_nonneg (hp i) (hq j), ?_, ?_⟩
    · intro i
      simp [← Finset.mul_sum, hq1]
    · intro j
      simp [← Finset.sum_mul, hp1]
  have hclosed : IsClosed (Plans p q) := by
    change IsClosed ({a : S → S → ℝ | ∀ i j, 0 ≤ a i j} ∩ (
      {a | ∀ i, ∑ j, a i j = p i} ∩ {a | ∀ j, ∑ i, a i j = q j}))
    simp only [Set.ofPred_forall]
    apply IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) (by fun_prop)
  have hcompact : IsCompact (Plans p q) := by
    refine (isCompact_Icc (α := S → S → ℝ) (a := 0) (b := 1)).of_isClosed_subset hclosed ?_
    intro b hb
    refine ⟨hb.1, fun i j ↦ ?_⟩
    calc
      b i j ≤ ∑ k, b i k := Finset.single_le_sum (fun k _ ↦ hb.1 i k) (Finset.mem_univ j)
      _ = p i := hb.2.1 i
      _ ≤ ∑ k, p k := Finset.single_le_sum (fun k _ ↦ hp k) (Finset.mem_univ i)
      _ = 1 := hp1
  have hcont : Continuous (cost : (S → S → ℝ) → ℝ) := by unfold cost; fun_prop
  obtain ⟨a, ha, hmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  have hnonneg (b : S → S → ℝ) (hb : b ∈ Plans p q) : 0 ≤ cost b :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg dist_nonneg (hb.1 i j)
  refine ⟨a, ha, hmin, ?_⟩
  constructor
  · intro hzero
    have hoff (i j : S) (hij : i ≠ j) : a i j = 0 := by
      have hbound : dist i j * a i j ≤ cost a :=
        (Finset.single_le_sum (f := fun k ↦ dist i k * a i k)
          (fun k _ ↦ mul_nonneg dist_nonneg (ha.1 i k)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k ↦ ∑ l, dist k l * a k l) (fun k _ ↦ Finset.sum_nonneg fun l _ ↦
          mul_nonneg dist_nonneg (ha.1 k l)) (Finset.mem_univ i))
      rw [hzero] at hbound
      exact le_antisymm (nonpos_of_mul_nonpos_right hbound (dist_pos.mpr hij)) (ha.1 i j)
    funext i
    calc
      p i = ∑ j, a i j := (ha.2.1 i).symm
      _ = a i i := Finset.sum_eq_single i (fun j _ hj ↦ hoff i j hj.symm) (by simp)
      _ = ∑ j, a j i := (Finset.sum_eq_single i (fun j _ hj ↦ hoff j i hj) (by simp)).symm
      _ = q i := ha.2.2 i
  · rintro rfl
    let b : S → S → ℝ := fun i j ↦ if i = j then p i else 0
    have hb : b ∈ Plans p p := by
      refine ⟨fun i j ↦ by by_cases h : i = j <;> simp [b, h, hp], ?_, ?_⟩
      · intro i
        simp [b]
      · intro j
        simp [b]
    have hcost : cost b = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      by_cases h : i = j <;> simp [b, h]
    exact le_antisymm ((hmin hb).trans_eq hcost) (hnonneg a ha)
