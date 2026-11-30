import OMAStatements.S_mo_249360

open OMA.S_mo_249360 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_249360.main := by
  intro 𝕜 _ n A a t₀ hA ha
  let E := Fin n → 𝕜
  let F (t : ℝ) : End 𝕜 n := A t - a t • 1
  let K (t : ℝ) : Submodule 𝕜 E := (F t).toLinearMap.ker
  let k := Module.finrank 𝕜 (K t₀)
  change (∀ᶠ t in 𝓝 t₀, Module.finrank 𝕜 (K t) = k) ↔ _
  constructor
  · intro hdim
    let L := (F t₀).toLinearMap.range
    let f : E →ₗ[𝕜] L := (F t₀).toLinearMap.rangeRestrict
    obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (by
      exact LinearMap.range_rangeRestrict _)
    obtain ⟨r, hr⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
    have hs' (z : L) : f (s z) = z := LinearMap.congr_fun hs z
    have hr' (z : L) : r z.val = z := LinearMap.congr_fun hr z
    let P : End 𝕜 n := (LinearMap.id - s.comp f).toContinuousLinearMap
    let Q : End 𝕜 n := (s.comp r).toContinuousLinearMap
    let T (t : ℝ) := P + Q * F t
    have hF : Continuous F := hA.sub (ha.smul continuous_const)
    have hTc : Continuous T := continuous_const.add (continuous_const.mul hF)
    have hT₀ : T t₀ = 1 := by
      apply ContinuousLinearMap.ext
      intro z
      change z - s (f z) + s (r ((F t₀) z)) = z
      rw [show r ((F t₀) z) = f z from hr' (f z), sub_add_cancel]
    have hUnits : ∀ᶠ t in 𝓝 t₀, IsUnit (T t) :=
      hTc.continuousAt (Units.isOpen.mem_nhds (by simp [hT₀]))
    obtain ⟨U, hU, hopen, ht₀⟩ := mem_nhds_iff.mp (hdim.and hUnits)
    let b₀ := Module.finBasis 𝕜 (K t₀)
    let base (i : Fin k) : E := (b₀ i).val
    have hBaseLI : LinearIndependent 𝕜 base :=
      b₀.linearIndependent.map' (K t₀).subtype (K t₀).ker_subtype
    have hBase : Submodule.span 𝕜 (Set.range base) = K t₀ := by
      change Submodule.span 𝕜 (Set.range ((K t₀).subtype ∘ b₀)) = _
      rw [Set.range_comp, ← Submodule.map_span, b₀.span_eq,
        Submodule.map_top, Submodule.range_subtype]
    let b (t : ℝ) (i : Fin k) : E := Ring.inverse (T t) (base i)
    refine ⟨U, b, hopen, ht₀, ?_, ?_⟩
    · intro i t ht
      obtain ⟨u, hu⟩ := (hU ht).2
      have hc : ContinuousAt (fun t => Ring.inverse (T t)) t := by
        have hInv : ContinuousAt (Ring.inverse : End 𝕜 n → End 𝕜 n) (T t) := by
          rw [← hu]
          exact NormedRing.inverse_continuousAt u
        exact hInv.comp hTc.continuousAt
      exact (hc.clm_apply continuousAt_const).continuousWithinAt
    · intro t ht
      obtain ⟨hd, ⟨u, hu⟩⟩ := hU ht
      have hi : Ring.inverse (T t) = (u⁻¹).val := by rw [← hu, Ring.inverse_unit]
      have hinv (z : E) : Ring.inverse (T t) (T t z) = z := by
        rw [hi, ← hu]
        exact congrArg (fun g : End 𝕜 n => g z) u.inv_mul
      have hBLI : LinearIndependent 𝕜 (b t) := by
        apply hBaseLI.map'
        rw [hi]
        apply LinearMap.ker_eq_bot.mpr
        intro v w hvw
        have he (z : E) : u.val ((u⁻¹).val z) = z :=
          congrArg (fun g : End 𝕜 n => g z) u.mul_inv
        change (u⁻¹).val v = (u⁻¹).val w at hvw
        exact (he v).symm.trans ((congrArg (fun z : E => u.val z) hvw).trans (he w))
      refine ⟨hBLI, ?_⟩
      have hle : K t ≤ Submodule.span 𝕜 (Set.range (b t)) := by
        intro z hz
        change (F t) z = 0 at hz
        change z ∈ Submodule.span 𝕜
          (Set.range ((Ring.inverse (T t)).toLinearMap ∘ base))
        rw [Set.range_comp, ← Submodule.map_span, hBase]
        refine ⟨T t z, ?_, hinv z⟩
        have he : T t z = z - s (f z) := by
          change z - s (f z) + s (r ((F t) z)) = _
          rw [hz, map_zero, map_zero, add_zero]
        change (F t₀) (T t z) = 0
        have hzero : f (T t z) = 0 := by
          rw [he, map_sub, hs', sub_self]
        exact congrArg Subtype.val hzero
      have hrank : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range (b t))) = k := by
        exact (finrank_span_eq_card hBLI).trans (Fintype.card_fin k)
      exact (Submodule.eq_of_le_of_finrank_le hle (hrank.trans hd.symm).le).symm
  · rintro ⟨U, b, hU, ht₀, _, hb⟩
    filter_upwards [hU.mem_nhds ht₀] with t ht
    have ⟨hLI, hspan⟩ := hb t ht
    change Module.finrank 𝕜 (eigenspace (A t) (a t)) = k
    rw [← hspan]
    exact (finrank_span_eq_card hLI).trans (Fintype.card_fin k)
