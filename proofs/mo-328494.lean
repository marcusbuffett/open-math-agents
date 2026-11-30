import OMAStatements.S_mo_328494

open OMA.S_mo_328494
open scoped BigOperators

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_328494.main := by
  intro X _ _ Y _ _ n i hi U hU hiU r hr hri f g hg hclose
  have hiCompact : IsCompact (Set.range i) := isCompact_range hi
  constructor
  · obtain ⟨δ, hδ, hδU⟩ := hiCompact.exists_thickening_subset_open hU hiU
    filter_upwards [hclose δ hδ] with k hk
    have hkg : Set.range (g k) ⊆ U := by
      rintro _ ⟨x, rfl⟩
      exact hδU (Metric.mem_thickening_iff.mpr ⟨i (f k x), ⟨_, rfl⟩, hk x⟩)
    refine ⟨hkg, continuousOn_univ.mp (hr.comp (hg k).continuousOn ?_)⟩
    intro x _
    exact hkg ⟨x, rfl⟩
  · intro ε hε
    have hcont : ∀ x ∈ Set.range i, ContinuousAt r x :=
      fun x hx => hr.continuousAt (hU.mem_nhds (hiU hx))
    obtain ⟨δ, hδ, hδr⟩ := Metric.mem_uniformity_dist.mp
      (hiCompact.uniformContinuousAt_of_continuousAt r hcont (Metric.dist_mem_uniformity hε))
    filter_upwards [hclose δ hδ] with k hk x
    have h := hδr (a := i (f k x)) (b := g k x) (by simpa [dist_comm] using hk x) ⟨_, rfl⟩
    change dist (r (i (f k x))) (r (g k x)) < ε at h
    simpa [hri, dist_comm] using h
