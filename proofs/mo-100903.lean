import OMAStatements.S_mo_100903

open OMA.S_mo_100903
open scoped BigOperators ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_100903.main := by
  classical
  intro M S μ hpos
  let w : (Fin M → S) → ℝ≥0∞ := fun p => ∏ i, μ (p i)
  have hw : ∑ p, w p = 1 := by
    have hμ : ∑ s : S, μ s = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
    have hp := Finset.sum_prod_piFinset (ι := Fin M)
      (Finset.univ : Finset S) (fun _ s => μ s)
    rw [Fintype.piFinset_univ] at hp
    simpa only [w, hμ, Finset.prod_const_one] using hp
  have reaches (p : Fin M → S) : (M : ℤ) ≤ position p Prod.fst M := by
    calc
      (M : ℤ) = ∑ _i : Fin M, (1 : ℤ) := by simp
      _ ≤ position p Prod.fst M := Finset.sum_le_sum fun i _ => by
        simp only [Fin.isLt, if_true]
        exact hpos (p i)
  have exists_crossing (p : Fin M → S) : ∃ k, (M : ℤ) ≤ position p Prod.fst k :=
    ⟨M, reaches p⟩
  let T : (Fin M → S) → ℕ := fun p => Nat.find (exists_crossing p)
  have ht_le (p : Fin M → S) : T p ≤ M := Nat.find_min' _ (reaches p)
  have ht_hit (p : Fin M → S) : (M : ℤ) ≤ position p Prod.fst (T p) :=
    Nat.find_spec (exists_crossing p)
  have ht_prev (p : Fin M → S) (k : ℕ) (hk : k < T p) :
      position p Prod.fst k < (M : ℤ) := lt_of_not_ge (Nat.find_min _ hk)
  refine ⟨PMF.ofFintype w hw, T, fun _ => rfl,
    fun p => ⟨ht_le p, ht_hit p, ht_prev p⟩, ?_⟩
  intro y
  rw [PMF.map_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (T p)]
  · by_cases h : position p Prod.snd (T p) = y
    · rw [if_pos h.symm, if_pos ⟨ht_hit p, ht_prev p, h⟩]
      rfl
    · rw [if_neg (Ne.symm h), if_neg (fun h' => h h'.2.2)]
  · intro k _ hk
    apply if_neg
    rintro ⟨hhit, hprev, _⟩
    have h₁ : T p ≤ k := Nat.find_min' _ hhit
    have h₂ : k ≤ T p := by
      by_contra hn
      exact (not_le_of_gt (hprev (T p) (lt_of_not_ge hn))) (ht_hit p)
    exact hk (le_antisymm h₂ h₁)
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (ht_le p))))
