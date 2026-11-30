import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Source: https://mathoverflow.net/questions/26663 -/

namespace OMA.S_mo_26663

open scoped BigOperators

/-- The incidence data of a tetrahedralization of a three-dimensional convex hull.
Its Euler characteristic is one. Interior triangular faces are counted twice
among the faces of tetrahedra, while boundary triangles are counted once. -/
structure Tetrahedralization (V : Type*) [Fintype V] [DecidableEq V] where
  edges : Finset (Finset V)
  cells : Finset (Finset V)
  triangleCount : ℕ
  boundaryTriangleCount : ℕ
  edge_card : ∀ e ∈ edges, e.card = 2
  cell_card : ∀ t ∈ cells, t.card = 4
  vertex_covered : ∀ v : V, ∃ t ∈ cells, v ∈ t
  euler : Fintype.card V + triangleCount = edges.card + cells.card + 1
  triangles : 4 * cells.card + boundaryTriangleCount = 2 * triangleCount
  boundary_min : 4 ≤ boundaryTriangleCount

/-- Expected tetrahedral degree under independent uniform choices of a vertex
and a tetrahedralization. It is at least one and at most four times the
edge-count bound on the number of tetrahedra, divided by n. -/
theorem main :
    ∀ (V T : Type*) [Fintype V] [DecidableEq V] [Fintype T] [Nonempty T]
      (tri : T → Tetrahedralization V),
      4 ≤ Fintype.card V →
      let n := Fintype.card V
      let mean := (∑ t : T, ∑ v : V, (((tri t).cells.filter (fun s => v ∈ s)).card : ℝ)) /
        ((Fintype.card T : ℝ) * (n : ℝ))
      1 ≤ mean ∧ mean ≤ (4 : ℝ) * ((n.choose 2 : ℝ) - n - 1) / n := by sorry

end OMA.S_mo_26663
