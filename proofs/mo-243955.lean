import OMAStatements.S_mo_243955

open OMA.S_mo_243955
open scoped BigOperators

private lemma bad_le {n k : ℕ}
    (a : Fin k ↪ Fin n) (j : Fin k) (bad : Finset (Fin n))
    (hbad : ∀ l, l ≠ j → a l ∈ bad) : k - 1 ≤ bad.card := by
  classical
  have hi : (Finset.univ.erase j).map a ⊆ bad := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hx
    exact hbad l (Finset.mem_erase.mp hl).1
  have hc := Finset.card_le_card hi
  simpa using hc

theorem OMA.solution : type_of% @OMA.S_mo_243955.main := by
  classical
  intro n k m hk hkn _ E a b hinj hedge hind
  let badRow (x : Fin n) := Finset.univ.filter fun y => ¬ E x y
  let badCol (y : Fin n) := Finset.univ.filter fun x => ¬ E x y
  have hrow (x : Fin n) : k - 1 ≤ (badRow x).card := by
    by_cases h : ∃ y, E x y
    · obtain ⟨y, hy⟩ := h
      obtain ⟨i, j, he⟩ := (hedge x y).mp hy
      have hx : a i j = x := congrArg Prod.fst he
      rw [← hx]
      exact bad_le (b i) j _ fun l hl => by
        simpa [badRow, hind, eq_comm] using hl
    · have he : badRow x = Finset.univ := by
        ext y
        have hy : ¬ E x y := fun hy => h ⟨y, hy⟩
        simp [badRow, hy]
      simpa [he] using (show k - 1 ≤ n by omega)
  have hcol (y : Fin n) : k - 1 ≤ (badCol y).card := by
    by_cases h : ∃ x, E x y
    · obtain ⟨x, hx⟩ := h
      obtain ⟨i, j, he⟩ := (hedge x y).mp hx
      have hy : b i j = y := congrArg Prod.snd he
      rw [← hy]
      exact bad_le (a i) j _ fun l hl => by
        simpa [badCol, hind] using hl
    · have he : badCol y = Finset.univ := by
        ext x
        have hx : ¬ E x y := fun hx => h ⟨x, hx⟩
        simp [badCol, hx]
      simpa [he] using (show k - 1 ≤ n by omega)
  let pair (p : Fin m × Fin k) : Fin n × Fin n := (a p.1 p.2, b p.1 p.2)
  have hcard : (Finset.univ.filter fun p : Fin n × Fin n => E p.1 p.2).card = m * k := by
    have he : (Finset.univ.filter fun p : Fin n × Fin n => E p.1 p.2) =
        Finset.univ.map (⟨pair, hinj⟩ : (Fin m × Fin k) ↪ (Fin n × Fin n)) := by
      ext ⟨x, y⟩
      simpa [pair, Prod.exists] using hedge x y
    simp [he]
  have hsumR : (∑ x, (badRow x).card) + m * k = n * n := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun p : Fin n × Fin n => E p.1 p.2)
    rw [hcard] at h
    have he : (Finset.univ.filter fun p : Fin n × Fin n => ¬ E p.1 p.2).card =
        ∑ x, (badRow x).card := by
      simp only [Finset.card_filter, badRow]
      rw [← Finset.univ_product_univ, Finset.sum_product]
    rw [he] at h
    simpa [add_comm] using h
  have hsumC : ∑ y, (badCol y).card = ∑ x, (badRow x).card := by
    simp only [badCol, badRow, Finset.card_filter]
    exact Finset.sum_comm
  have hn : n * (k - 1) + n * (n + 1 - k) = n * n := by
    rw [← Nat.mul_add]
    congr 1
    omega
  by_contra! hle
  have hsum : ∑ x, (badRow x).card ≤ ∑ _x : Fin n, (k - 1) := by
    simp
    omega
  have hr (x : Fin n) : (badRow x).card = k - 1 := by
    apply le_antisymm _ (hrow x)
    by_contra! hh
    exact (not_lt_of_ge hsum) (Finset.sum_lt_sum (fun y _ => hrow y) ⟨x, Finset.mem_univ _, hh⟩)
  have hc (y : Fin n) : (badCol y).card = k - 1 := by
    apply le_antisymm _ (hcol y)
    by_contra! hh
    have h := Finset.sum_lt_sum (fun x _ => hcol x) ⟨y, Finset.mem_univ _, hh⟩
    rw [hsumC] at h
    exact (not_lt_of_ge hsum) h
  have row_eq (i : Fin m) (j : Fin k) :
      badRow (a i j) = (Finset.univ.erase j).map (b i) := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro x hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hx
      simpa [badRow, hind, eq_comm] using (Finset.mem_erase.mp hl).1
    · simp [hr]
  have col_eq (i : Fin m) (j : Fin k) :
      badCol (b i j) = (Finset.univ.erase j).map (a i) := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    · intro x hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hx
      simpa [badCol, hind] using (Finset.mem_erase.mp hl).1
    · simp [hc]
  have hpos : 0 < m := by
    have : 0 < n * (n + 1 - k) := Nat.mul_pos (by omega) (by omega)
    by_contra! hm
    have : m = 0 := by omega
    simp [this] at hle
    omega
  let i : Fin m := ⟨0, hpos⟩
  let j : Fin k := ⟨0, by omega⟩
  have hexists : ∃ x : Fin n, x ∉ Set.range (a i) := by
    by_contra! hn'
    have hs : Function.Surjective (a i) := hn'
    exact (not_le_of_gt hkn) (by simpa using Fintype.card_le_of_surjective (a i) hs)
  obtain ⟨x, hx⟩ := hexists
  have hAx : ∀ l, E x (b i l) := by
    intro l
    by_contra h
    have hm : x ∈ badCol (b i l) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [col_eq] at hm
    obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hm
    exact hx ⟨q, hq⟩
  have hyEx : (badRow x).Nonempty := by
    rw [← Finset.card_pos, hr]
    omega
  obtain ⟨y, hy⟩ := hyEx
  have hnot : ¬ E x y := (Finset.mem_filter.mp hy).2
  have hed : E (a i j) y := by
    by_contra h
    have hm : y ∈ badRow (a i j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [row_eq] at hm
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hm
    exact hnot (hAx q)
  obtain ⟨i', j', hpair⟩ := (hedge _ _).mp hed
  have hy' : y = b i' j' := (congrArg Prod.snd hpair).symm
  have hx' : x ∈ badCol (b i' j') := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy' ▸ hnot⟩
  rw [col_eq] at hx'
  obtain ⟨l', hl', rfl⟩ := Finset.mem_map.mp hx'
  have hdis : Disjoint (badRow (a i' j')) (badRow (a i' l')) := by
    have ha' : a i' j' = a i j := congrArg Prod.fst hpair
    rw [ha']
    apply Finset.disjoint_left.mpr
    intro v hv hu
    rw [row_eq] at hv
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hv
    exact (Finset.mem_filter.mp hu).2 (hAx q)
  have hunion : badRow (a i' j') ∪ badRow (a i' l') ⊆ Finset.univ.map (b i') := by
    rw [row_eq, row_eq]
    exact Finset.union_subset (Finset.map_subset_map.mpr (Finset.subset_univ _))
      (Finset.map_subset_map.mpr (Finset.subset_univ _))
  have h := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdis, hr, hr] at h
  simp at h
  omega
