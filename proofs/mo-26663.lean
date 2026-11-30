import OMAStatements.S_mo_26663

open OMA.S_mo_26663
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_26663.main := by
  classical
  intro V T _ _ _ _ tri hn
  dsimp only
  let n := Fintype.card V
  let m := Fintype.card T
  let D (t : T) (v : V) : ℝ := ((tri t).cells.filter (fun s => v ∈ s)).card
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (Fintype.card_pos (α := T))
  have hmn := mul_pos hm' hn'
  change 1 ≤ (∑ t : T, ∑ v : V, D t v) / ((m : ℝ) * n) ∧
    (∑ t : T, ∑ v : V, D t v) / ((m : ℝ) * n) ≤ 4 * ((n.choose 2 : ℝ) - n - 1) / n
  constructor
  · apply (le_div_iff₀ hmn).mpr
    have h (t : T) (v : V) : 1 ≤ D t v := by
      obtain ⟨s, hs, hv⟩ := (tri t).vertex_covered v
      have hd : 1 ≤ ((tri t).cells.filter (fun c => v ∈ c)).card :=
        Finset.one_le_card.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hv⟩⟩
      dsimp only [D]
      exact_mod_cast hd
    simpa [m, n] using Finset.sum_le_sum (s := (Finset.univ : Finset T))
      (fun t _ => Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => h t v))
  · have hedges (t : T) : (tri t).edges.card ≤ n.choose 2 := by
      have hsub : (tri t).edges ⊆ (Finset.univ : Finset V).powersetCard 2 := by
        intro e he
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (tri t).edge_card e he⟩
      simpa [n] using Finset.card_le_card hsub
    have hcells (t : T) : ((tri t).cells.card : ℝ) ≤ (n.choose 2 : ℝ) - n - 1 := by
      have h := (tri t).euler
      have h' := (tri t).triangles
      have h'' := (tri t).boundary_min
      have he := hedges t
      have hnEq : Fintype.card V = n := rfl
      rw [hnEq] at h
      have hnat : (tri t).cells.card + n + 1 ≤ n.choose 2 := by omega
      have hreal : ((tri t).cells.card : ℝ) + n + 1 ≤ n.choose 2 := by exact_mod_cast hnat
      linarith
    have hdegree (t : T) : (∑ v : V, D t v) = 4 * ((tri t).cells.card : ℝ) := by
      simp only [D, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm]
      have h (s : Finset V) (hs : s ∈ (tri t).cells) :
          (∑ v : V, if v ∈ s then (1 : ℝ) else 0) = 4 := by
        rw [← Finset.sum_filter]
        simp [(tri t).cell_card s hs]
      rw [Finset.sum_congr rfl h]
      simp [mul_comm]
    have hsum : (∑ t : T, ∑ v : V, D t v) ≤ (m : ℝ) * (4 * ((n.choose 2 : ℝ) - n - 1)) := by
      simpa [m] using Finset.sum_le_sum (s := (Finset.univ : Finset T))
        (fun t _ => (hdegree t).le.trans (mul_le_mul_of_nonneg_left (hcells t) (by norm_num)))
    apply (div_le_iff₀ hmn).mpr
    calc
      _ ≤ (m : ℝ) * (4 * ((n.choose 2 : ℝ) - n - 1)) := hsum
      _ = _ := by field_simp
