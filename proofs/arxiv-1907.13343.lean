import OMAStatements.S_arxiv_1907_13343

open OMA.S_arxiv_1907_13343

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_13343.main := by
  classical
  intro n k _ hk M N hM _
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨B, hB⟩ := M.matroid.exists_isBase
    have hBM : M.matroid.IsBase (B.toFinset : Set (Fin n)) := by simpa using hB
    have hBN := (he B.toFinset).mp hBM
    rw [M.bases_exact] at hBM
    rw [N.bases_exact, Finset.card_map] at hBN
    have hrank := hBM.1.symm.trans hBN.1
    have htransport (A : Finset (Fin n)) :
        A ∈ M.circuitHyperplanes ↔ A.map e.toEmbedding ∈ N.circuitHyperplanes := by
      have h := he A
      rw [M.bases_exact, N.bases_exact, Finset.card_map, ← hrank] at h
      constructor
      · intro hA
        by_contra hN
        exact ((h.mpr ⟨M.circuits_card A hA, hN⟩).2) hA
      · intro hA
        by_contra hM
        have hcard := N.circuits_card _ hA
        rw [Finset.card_map, ← hrank] at hcard
        exact ((h.mp ⟨hcard, hM⟩).2) hA
    let eC : M.circuitHyperplanes ≃ N.circuitHyperplanes :=
      e.finsetCongr.subtypeEquiv htransport
    let a : Fin k ≃ M.circuitHyperplanes := (Finset.equivFinOfCardEq hM).symm
    let b := a.trans eC
    refine ⟨a, b, ?_⟩
    have hpattern (x : Fin n) :
        pattern (fun i => (a i).val) x = pattern (fun i => (b i).val) (e x) := by
      ext i
      change i ∈ pattern (fun j => (a j).val) x ↔ i ∈ pattern (fun j => (b j).val) (e x)
      simp only [pattern, Finset.mem_filter, Finset.mem_univ, true_and]
      change x ∈ (a i).val ↔ e x ∈ (a i).val.map e.toEmbedding
      simp
    funext I
    exact Fintype.card_congr
      (e.subtypeEquiv fun x => by rw [hpattern x])
  · rintro ⟨a, b, h⟩
    let pa := pattern (fun i => (a i).val)
    let pb := pattern (fun i => (b i).val)
    have hcard (I : Finset (Fin k)) :
        Fintype.card {x : Fin n // pa x = I} = Fintype.card {x : Fin n // pb x = I} :=
      congrFun h I
    let fiber (I : Finset (Fin k)) : {x : Fin n // pa x = I} ≃ {x : Fin n // pb x = I} :=
      Fintype.equivOfCardEq (hcard I)
    let e := Equiv.ofFiberEquiv fiber
    have hpattern (x : Fin n) : pb (e x) = pa x := Equiv.ofFiberEquiv_map fiber x
    have htransport (i : Fin k) : (a i).val.map e.toEmbedding = (b i).val := by
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      have hm := congrArg (fun I : Finset (Fin k) => i ∈ I) (hpattern x)
      simpa [pa, pb, pattern, eq_comm] using hm
    let i₀ : Fin k := ⟨0, hk⟩
    have hrank : M.rank = N.rank := by
      rw [← M.circuits_card _ (a i₀).property, ← N.circuits_card _ (b i₀).property,
        ← htransport i₀, Finset.card_map]
    have hmem (A : Finset (Fin n)) :
        A ∈ M.circuitHyperplanes ↔ A.map e.toEmbedding ∈ N.circuitHyperplanes := by
      constructor
      · intro ha
        obtain ⟨i, hi⟩ := a.surjective ⟨A, ha⟩
        have hval : (a i).val = A := congrArg Subtype.val hi
        rw [← hval, htransport]
        exact (b i).property
      · intro hB
        obtain ⟨i, hi⟩ := b.surjective ⟨A.map e.toEmbedding, hB⟩
        have hi' : (b i).val = A.map e.toEmbedding := congrArg Subtype.val hi
        have hmap := (htransport i).trans hi'
        have hval := Finset.map_injective e.toEmbedding hmap
        exact hval ▸ (a i).property
    refine ⟨e, fun A => ?_⟩
    rw [M.bases_exact, N.bases_exact, Finset.card_map, hrank, hmem A]
