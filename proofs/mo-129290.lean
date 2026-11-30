import OMAStatements.S_mo_129290

open OMA.S_mo_129290
open scoped BigOperators

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_129290.main := by
  intro V _ G _ conn
  dsimp only
  intro x y
  let d := (G.dist x y : ℤ)
  let a (z : V) := G.adjMatrix ℤ z y
  let e (z : V) := (G.dist x z : ℤ)
  have calcAt (z : V) :
      ((e z - d) * a z =
        (if G.Adj y z ∧ e z = d + 1 then 1 else 0) -
        (if G.Adj y z ∧ e z = d + -1 then 1 else 0)) ∧
      ((e z - d) ^ 2 * a z =
        (if G.Adj y z ∧ e z = d + 1 then 1 else 0) +
        (if G.Adj y z ∧ e z = d + -1 then 1 else 0)) := by
    by_cases h : G.Adj y z
    · have hyz := SimpleGraph.dist_eq_one_iff_adj.mpr h
      have hzy := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
      have h₁ : G.dist x z ≤ G.dist x y + G.dist y z := conn.dist_triangle
      have h₂ : G.dist x y ≤ G.dist x z + G.dist z y := conn.dist_triangle
      have hs : e z = d + 1 ∨ e z = d ∨ e z = d + -1 := by
        dsimp [e, d]
        omega
      rcases hs with hs | hs | hs <;>
        simp [h, h.symm, a, SimpleGraph.adjMatrix_apply, hs]
    · have h' : ¬ G.Adj z y := fun hh => h hh.symm
      simp [h, h', a, SimpleGraph.adjMatrix_apply]
  have hf : (∑ z, (e z - d) * a z) =
      neighborCounts G x y 1 - neighborCounts G x y (-1) := by
    simp_rw [fun z => (calcAt z).1, Finset.sum_sub_distrib, neighborCounts, e, d]
  have hs : (∑ z, (e z - d) ^ 2 * a z) =
      neighborCounts G x y 1 + neighborCounts G x y (-1) := by
    simp_rw [fun z => (calcAt z).2, Finset.sum_add_distrib, neighborCounts, e, d]
  have hf' : (∑ z, (e z - d) * a z) = (∑ z, e z * a z) - d * ∑ z, a z := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hs' : (∑ z, (e z - d) ^ 2 * a z) =
      (∑ z, e z ^ 2 * a z) - 2 * d * (∑ z, e z * a z) + d ^ 2 * ∑ z, a z := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
  change
    2 * neighborCounts G x y 1 =
      ((∑ z, e z ^ 2 * a z) - 2 * d * (∑ z, e z * a z) + d ^ 2 * ∑ z, a z) +
        ((∑ z, e z * a z) - d * ∑ z, a z) ∧
    2 * neighborCounts G x y (-1) =
      ((∑ z, e z ^ 2 * a z) - 2 * d * (∑ z, e z * a z) + d ^ 2 * ∑ z, a z) -
        ((∑ z, e z * a z) - d * ∑ z, a z)
  rw [← hf', ← hs', hf, hs]
  constructor <;> ring
