import OMAStatements.S_mo_222862

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_222862.main := by
  intro f M hp hmono _ t hfr hMr g
  refine ⟨hfr.rpow hMr (Or.inl (hp t).ne'), ?_, ?_⟩
  · intro fl Ml hfl hMl
    have hfpos : 0 < fl := by
      have ht' : t - 1 < t := by linarith
      have heav : ∀ᶠ s in 𝓝[<] t, t - 1 < s := nhdsWithin_le_nhds (Ioi_mem_nhds ht')
      exact (hp (t - 1)).trans_le (ge_of_tendsto hfl (heav.mono fun _ hs => hmono hs.le))
    exact tendsto_const_nhds.sub (hfl.rpow hMl (Or.inl hfpos.ne'))
  · intro df dM hd hdM
    exact hd.rpow hdM (hp t)
