import OMAStatements.S_mo_445103

open OMA.S_mo_445103 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_445103.main := by
  classical
  intro X _ P _ _ r g hg
  dsimp only
  let e : Limit r := ⟨fun _ => 1, fun _ _ _ => map_one _⟩
  have he : Tendsto g cofinite (𝓝 e) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro s
    have hev : ∀ᶠ x in (cofinite : Filter X), (g x).val s = 1 :=
      s.eventually_cofinite_notMem.mono fun _ hx => hg _ _ hx
    exact tendsto_const_nhds.congr' (hev.mono fun _ hx => hx.symm)
  refine ⟨he, ?_⟩
  intro H _ _ _ h hh
  rintro ⟨φ, hφ, hφe, hφg⟩
  have h₁ : Tendsto (φ ∘ g) cofinite (𝓝 (1 : H)) := by
    change φ e = 1 at hφe
    rw [← hφe]
    exact (hφ.continuousAt (x := e)).tendsto.comp he
  have h₂ : Tendsto (φ ∘ g) cofinite (𝓝 h) :=
    tendsto_const_nhds.congr (fun x => (hφg x).symm)
  exact hh (tendsto_nhds_unique h₂ h₁)
