import OMAStatements.S_mo_324179

open OMA.S_mo_324179
open scoped BigOperators

open Set

theorem OMA.solution : type_of% @OMA.S_mo_324179.main := by
  intro X Y _ _ _ _ f hf ⟨s, hs, hfs⟩ d hdim ι _ U ho hcover
  obtain ⟨k, V, hVo, hVcover, hsub, hmul⟩ :=
    hdim (fun i => f ⁻¹' U i) (fun i => (ho i).preimage hf) (fun x => hcover (f x))
  refine ⟨k, fun j => s ⁻¹' V j, fun j => (hVo j).preimage hs,
    fun y => hVcover (s y), ?_, fun y => hmul (s y)⟩
  intro j
  obtain ⟨i, hi⟩ := hsub j
  refine ⟨i, fun y hy => ?_⟩
  have h : f (s y) ∈ U i := hi hy
  rwa [hfs y] at h
