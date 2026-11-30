import OMAStatements.S_mo_257710


open MeasureTheory OMA.S_mo_257710

theorem OMA.solution : type_of% @OMA.S_mo_257710.main := by
  intro X Y m f hf
  dsimp only
  let q : X → Quotient (fiberRelation f) := Quotient.mk _
  letI : MeasurableSpace Y := m
  letI : MeasurableSpace X := m.comap f
  letI : MeasurableSpace (Quotient (fiberRelation f)) := (m.comap f).map q
  let F := fiberMap f
  have hs : Function.Surjective q := Quotient.mk_surjective
  have hF : ∀ x, F (q x) = f x := fun _ => rfl
  have hbij : Function.Bijective F := by
    constructor
    · intro a b
      obtain ⟨x, rfl⟩ := hs a
      obtain ⟨y, rfl⟩ := hs b
      exact fun h => Quotient.sound h
    · intro y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨q x, rfl⟩
  classical
  let e := Equiv.ofBijective F hbij
  constructor
  · refine ⟨⟨e, ?_, ?_⟩, rfl⟩
    · intro s hm
      change MeasurableSet[(m.comap f).map q] (F ⁻¹' s)
      exact ⟨s, hm, rfl⟩
    · intro s hm
      change MeasurableSet[(m.comap f).map q] s at hm
      obtain ⟨t, ht, heq⟩ := hm
      convert ht using 1
      ext y
      obtain ⟨x, rfl⟩ := hf y
      have he : e.symm (f x) = q x := e.symm_apply_apply (q x)
      change (e.symm (f x) ∈ s) ↔ (f x ∈ t)
      rw [he]
      exact (Set.ext_iff.mp heq x).symm
  · have hm : Measurable f := fun s hs => ⟨s, hs, rfl⟩
    have htransport (μ : Measure X) (ν : Measure Y) :
        Measure.map f μ = ν ↔ ∀ s : Set Y, MeasurableSet s → μ (f ⁻¹' s) = ν s := by
      constructor
      · intro h s hs
        rw [← Measure.map_apply hm hs, h]
      · intro h
        exact Measure.ext fun s hs => (Measure.map_apply hm hs).trans (h s hs)
    refine ⟨htransport, fun ν => ?_⟩
    obtain ⟨g, hg⟩ := hf.hasRightInverse
    have hgmeas : Measurable g := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Set.preimage_preimage]
      change MeasurableSet ((f ∘ g) ⁻¹' t)
      rwa [hg.comp_eq_id, Set.preimage_id]
    have hmap : Measure.map f (Measure.map g ν) = ν := by
      rw [Measure.map_map hm hgmeas, hg.comp_eq_id, Measure.map_id]
    refine ⟨Measure.map g ν, hmap, fun μ hμ => Measure.ext ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ((htransport μ ν).mp hμ t ht).trans (((htransport _ ν).mp hmap t ht).symm)
