import OMAStatements.S_mo_337098

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_337098.main := by
  intro C D _ _ L W _ hsat X Y
  constructor
  · intro _
    constructor
    · rintro ⟨e⟩
      obtain ⟨p, hp⟩ := Localization.exists_leftFraction L W e.hom
      have hcomp : e.hom ≫ L.map p.s = L.map p.f := by rw [hp, p.map_comp_map_s]
      have h : IsIso (L.map p.f) := hcomp ▸ (inferInstance : IsIso (e.hom ≫ L.map p.s))
      exact ⟨_, p.f, p.s, hsat p.f h, p.hs⟩
    · rintro ⟨Z, f, g, hf, hg⟩
      have := Localization.inverts L W f hf
      have := Localization.inverts L W g hg
      exact ⟨(asIso (L.map f)).trans (asIso (L.map g)).symm⟩
  · intro _
    constructor
    · rintro ⟨e⟩
      obtain ⟨p, hp⟩ := Localization.exists_rightFraction L W e.hom
      have hcomp : L.map p.s ≫ e.hom = L.map p.f := by rw [hp, p.map_s_comp_map]
      have h : IsIso (L.map p.f) := hcomp ▸ (inferInstance : IsIso (L.map p.s ≫ e.hom))
      exact ⟨_, p.s, p.f, p.hs, hsat p.f h⟩
    · rintro ⟨Z, f, g, hf, hg⟩
      have := Localization.inverts L W f hf
      have := Localization.inverts L W g hg
      exact ⟨(asIso (L.map f)).symm.trans (asIso (L.map g))⟩
