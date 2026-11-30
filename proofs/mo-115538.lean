import OMAStatements.S_mo_115538

open MeasureTheory ProbabilityTheory Filter Topology Function

theorem OMA.solution : type_of% @OMA.S_mo_115538.main := by
  intro Ω E mΩ _ _ _ _ _ _ _ _ P _ m hm H D M hH hD hM hder hbound F G
  let : MeasurableSpace Ω := mΩ
  have hmeasH (t : ℝ) : Measurable (fun y => H (t, y)) := hH.comp measurable_prodMk_left
  have hmeasD (t : ℝ) : Measurable (fun y => D (t, y)) := hD.comp measurable_prodMk_left
  have hnormH (t : ℝ) (Q : Measure Ω) (hMQ : Integrable M Q) :
      Integrable (fun y => H (t, y)) Q :=
    hMQ.mono' (hmeasH t).aestronglyMeasurable <|
      Eventually.of_forall fun y => (hbound t y).1
  have hnormD (t : ℝ) : Integrable (fun y => D (t, y)) P :=
    hM.mono' (hmeasD t).aestronglyMeasurable <|
      Eventually.of_forall fun y => (hbound t y).2
  refine ⟨fun t => (condExp_ae_eq_integral_condExpKernel hm (hnormH t P hM)).symm,
    fun t => (condExp_ae_eq_integral_condExpKernel hm (hnormD t)).symm, ?_, ?_⟩
  · filter_upwards [hM.condExpKernel_ae (m := m)] with ω hMω
    intro t
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.univ) (x₀ := t) (bound := M) (F := fun t y => H (t, y))
      (F' := fun t y => D (t, y)) (by simp)
      (Eventually.of_forall fun s => (hmeasH s).aestronglyMeasurable)
      (hnormH t (condExpKernel (mΩ := mΩ) P m ω) hMω) (hmeasD t).aestronglyMeasurable
      (Eventually.of_forall fun y s _ => (hbound s y).2) hMω
      (Eventually.of_forall fun y s _ => hder s y)).2
  · intro u hu
    let m' := m ⊓ mΩ
    have hX : @Measurable Ω Ω mΩ m' id := measurable_id.mono le_rfl inf_le_right
    have hu' : Measurable[m', inferInstance] u := hu.mono (show m ≤ m ⊓ mΩ from le_inf le_rfl hm) le_rfl
    have hpair : @Measurable (Ω × Ω) E (m'.prod mΩ) _ (fun p => D (u p.1, p.2)) :=
      hD.comp ((hu'.comp measurable_fst).prodMk measurable_snd)
    have hmy : Measurable[mΩ, borel ℝ] u := hu.mono hm le_rfl
    have hI : @Measurable Ω Ω mΩ mΩ id := @measurable_id Ω mΩ
    have hin : Integrable (fun y => D (u y, y)) P :=
      hM.mono' (hD.comp (hmy.prodMk hI)).aestronglyMeasurable <|
        Eventually.of_forall fun y => (hbound (u y) y).2
    have he := @condExp_prod_ae_eq_integral_condDistrib Ω Ω Ω E mΩ _ _ _ mΩ P _
      id id m' (fun p => D (u p.1, p.2)) _ _ hX aemeasurable_id hpair.stronglyMeasurable hin
    have ha : (fun ω => G ω (u ω)) =ᵐ[P] P[fun ω => D (u ω, ω) | m'] := by
      simpa only [MeasurableSpace.comap_id, id_eq, G, condExpKernel_apply_eq_condDistrib]
        using he.symm
    simpa only [m', inf_of_le_left hm] using ha
