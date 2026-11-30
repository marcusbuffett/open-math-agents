import OMAStatements.S_mo_188329

open OMA.S_mo_188329
open scoped BigOperators

open IsLocalization Localization

theorem OMA.solution : type_of% @OMA.S_mo_188329.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B _ _ _ s hs h
    apply Algebra.FiniteType.of_span_eq_top_target s hs
    exact fun r hr => h ⟨r, hr⟩
  · intro A B _ _ _ s hs h
    classical
    obtain ⟨t, ht, htspan⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
    let M (r : t) := Localization.Away (r.val : B)
    have (r : t) : Module.Finite A (M r) := h ⟨r, ht r.property⟩
    let loc : B →ₐ[A] ∀ r : t, M r :=
      AlgHom.pi fun r => IsScalarTower.toAlgHom A B (M r)
    have hinj : Function.Injective loc := by
      intro x y hxy
      apply algebraMap_injective_of_span_eq_top (t : Set B) htspan
      funext r
      exact congrFun hxy r
    have : Module.Finite A (∀ r : t, M r) := Module.Finite.pi
    have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_injective loc hinj
    have : Algebra.FiniteType A B := Algebra.FiniteType.of_span_eq_top_target s hs
      (fun r hr => (h ⟨r, hr⟩).finiteType)
    exact Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨inferInstance, inferInstance⟩
  · intro B _ s hs
    constructor
    · intro h
      refine (isNoetherianRing_iff_ideal_fg B).2 fun I => I.fg_of_localizationSpan s hs fun r => ?_
      exact (isNoetherianRing_iff_ideal_fg _).1 (h r) _
    · intro h
      constructor
      intro x hx
      apply algebraMap_injective_of_span_eq_top s hs
      funext r
      let : IsReduced (Localization.Away (r.val : B)) := h r
      exact (hx.map (algebraMap B (Localization.Away r.val))).eq_zero.trans
        (map_zero (algebraMap B (Localization.Away r.val))).symm
  · intro B C D _ _ _ _ _ f g
    exact isReduced_of_injective (ringPullback f g).subtype Subtype.val_injective
