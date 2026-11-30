import OMAStatements.S_mo_322075

theorem OMA.solution : type_of% @OMA.S_mo_322075.main := by
  intro n hn ⟨edges, faces, left, right, boundary, hdegree, hfaces, htotal, hEuler, hcover⟩
  have hMin : 2 * n ≤ edges.card := by
    calc
      _ = ∑ _ : Fin n, (2 : ℕ) := by simp [mul_comm]
      _ ≤ ∑ j : Fin n, (edges.filter (fun e => e.2 = j)).card :=
        Finset.sum_le_sum fun j _ => hdegree j
      _ = _ := (Finset.card_eq_sum_card_fiberwise
        (f := Prod.snd) (t := Finset.univ) (by simp)).symm
  let missing := Finset.univ \ edges
  let exposed (i : Fin faces) := (left i).product (right i) \ boundary i
  have hExposed (i : Fin faces) : (exposed i).card ≤ 3 * ((left i).card - 2) := by
    obtain ⟨h₂, heq, hbd, hsub⟩ := hfaces i
    have h₃ : (left i).card ≤ 3 := by
      simpa using (Finset.card_le_univ (left i))
    have hp : ((left i).product (right i)).card = (left i).card * (right i).card :=
      Finset.card_product _ _
    rw [show exposed i = _ from rfl, Finset.card_sdiff_of_subset hsub, hp, hbd, ← heq]
    have hcases : (left i).card = 2 ∨ (left i).card = 3 := by omega
    rcases hcases with h | h <;> simp [h]
  have hsum : (∑ i : Fin faces, ((left i).card - 2)) + 2 * faces = edges.card := by
    have ha : (∑ i : Fin faces, (left i).card) = edges.card := by
      have ht : (∑ i : Fin faces, (boundary i).card) = 2 * ∑ i : Fin faces, (left i).card := by
        simp only [(hfaces _).2.2.1, Finset.mul_sum]
      omega
    have hi (i : Fin faces) : (left i).card - 2 + 2 = (left i).card :=
      Nat.sub_add_cancel (hfaces i).1
    rw [← ha, ← Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_add_distrib]
    simp [mul_comm]
  have hcount : missing.card ≤ 3 * ∑ i : Fin faces, ((left i).card - 2) := by
    calc
      _ ≤ (Finset.univ.biUnion exposed).card :=
        Finset.card_le_card (fun e he => Finset.mem_biUnion.mpr (by
          obtain ⟨i, hi⟩ := hcover e (Finset.mem_sdiff.mp he).2
          exact ⟨i, Finset.mem_univ i, hi⟩))
      _ ≤ ∑ i : Fin faces, (exposed i).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin faces, 3 * ((left i).card - 2) := Finset.sum_le_sum fun i _ => hExposed i
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hmissing : missing.card = 3 * n - edges.card := by
    simp [missing, Finset.card_sdiff_of_subset (Finset.subset_univ edges), Fintype.card_prod]
  have hu : edges.card ≤ 3 * n := by
    simpa [Fintype.card_prod] using Finset.card_le_univ edges
  omega
