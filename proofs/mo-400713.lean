import OMAStatements.S_mo_400713
import Mathlib

open Finset OMA.S_mo_400713

universe u

private theorem detects {α : Type u} [MetricSpace α] {n : ℕ} (p : Fin n → α) (t : ℝ) :
    0 < (adjacency p t * adjacency p t * adjacency p t).trace ↔
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ t ≤ candidate p i j k := by
  classical
  let A := adjacency p t
  change 0 < (A * A * A).trace ↔ _
  have entry (i j : Fin n) : A i j ≠ 0 ↔ i ≠ j ∧ t ≤ dist (p i) (p j) := by
    change adjacency p t i j ≠ 0 ↔ _
    unfold adjacency
    split <;> simp_all
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_mul,
    Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    mem_univ, true_and, Nat.pos_iff_ne_zero, mul_ne_zero_iff, entry, candidate, le_min_iff]
  constructor
  · rintro ⟨i, k, j, ⟨⟨hij, hdij⟩, ⟨hjk, hdjk⟩⟩, hki, hdki⟩
    exact ⟨i, j, k, hij, hjk, hki, hdij, hdjk, hdki⟩
  · rintro ⟨i, j, k, hij, hjk, hki, hdij, hdjk, hdki⟩
    exact ⟨i, k, j, ⟨⟨hij, hdij⟩, ⟨hjk, hdjk⟩⟩, hki, hdki⟩

theorem OMA.solution : type_of% @OMA.S_mo_400713.main := by
  classical
  intro α _ n p
  refine ⟨detects p, fun hn => ?_⟩
  let valid := (univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun ijk => ijk.1 ≠ ijk.2.1 ∧ ijk.2.1 ≠ ijk.2.2 ∧ ijk.2.2 ≠ ijk.1)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hvalid : ∀ i j k, (i,j,k) ∈ valid ↔ i ≠ j ∧ j ≠ k ∧ k ≠ i := by
    simp [valid]
  obtain ⟨⟨i₀, j₀, k₀⟩, hm, hmax⟩ := valid.exists_max_image
    (fun ijk => candidate p ijk.1 ijk.2.1 ijk.2.2)
    ⟨(i,j,k), (hvalid _ _ _).mpr (by simp [i, j, k, Fin.ext_iff])⟩
  obtain ⟨hij, hjk, hki⟩ := (hvalid _ _ _).mp hm
  have hopt (t : ℝ) : (0 < (adjacency p t * adjacency p t * adjacency p t).trace) ↔
      t ≤ candidate p i₀ j₀ k₀ := by
    rw [detects]
    constructor
    · rintro ⟨a,b,c,hab,hbc,hca,ht⟩
      exact ht.trans (hmax (a,b,c) ((hvalid _ _ _).mpr ⟨hab,hbc,hca⟩))
    · exact fun ht => ⟨i₀,j₀,k₀,hij,hjk,hki,ht⟩
  rcases min_choice (dist (p i₀) (p j₀)) (min (dist (p j₀) (p k₀)) (dist (p k₀) (p i₀))) with e | e
  · exact ⟨i₀, j₀, hij, fun t => (hopt t).trans (by rw [candidate, e])⟩
  · rcases min_choice (dist (p j₀) (p k₀)) (dist (p k₀) (p i₀)) with e' | e'
    · exact ⟨j₀, k₀, hjk, fun t => (hopt t).trans (by rw [candidate, e, e'])⟩
    · exact ⟨k₀, i₀, hki, fun t => (hopt t).trans (by rw [candidate, e, e'])⟩
