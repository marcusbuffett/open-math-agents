import OMAStatements.S_mo_497244

open OMA.S_mo_497244
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

private theorem fiberArrowsInitial {J I : Type*} [Category* J] [Category* I]
    (p : J ⥤ I) [p.IsFibered] (i : I) : (fiberArrows p i).Initial := by
  constructor
  intro y
  obtain ⟨x, φ, hφ⟩ := Functor.IsPreFibered.exists_isCartesian' y.hom
  let a : p.Fiber i := ⟨x, IsHomLift.domain_eq p y.hom φ⟩
  let z : CostructuredArrow (fiberArrows p i) y :=
    CostructuredArrow.mk (StructuredArrow.homMk (f := (fiberArrows p i).obj a) φ (by
      change eqToHom a.property.symm ≫ p.map φ = y.hom
      simpa using (IsHomLift.fac p y.hom φ).symm))
  have : Nonempty (CostructuredArrow (fiberArrows p i) y) := ⟨z⟩
  have toZ (b : CostructuredArrow (fiberArrows p i) y) : Nonempty (b ⟶ z) := by
    let ψ := b.hom.right
    have hψ : p.IsHomLift y.hom ψ := IsHomLift.of_fac p _ _ b.left.property rfl (by
      simpa [fiberArrows, ψ] using (StructuredArrow.w b.hom).symm)
    let τ := Functor.IsCartesian.map p y.hom φ ψ
    let τ' : b.left ⟶ a := ⟨τ, Functor.IsCartesian.map_isHomLift p y.hom φ ψ⟩
    refine ⟨CostructuredArrow.homMk τ' ?_⟩
    apply StructuredArrow.hom_ext
    change τ ≫ φ = ψ
    exact Functor.IsCartesian.fac p y.hom φ ψ
  refine { zigzag_isPreconnected ?_ with }
  intro b c
  exact (Zigzag.of_hom (toZ b).some).trans (Zigzag.of_hom (toZ c).some).symm

theorem OMA.solution : type_of% @OMA.S_mo_497244.main := by
  intro J I C _ _ _ p _ F _ hF
  let (i : I) : (fiberArrows p i).Initial := fiberArrowsInitial p i
  let (i : I) : p.HasPointwiseRightKanExtensionAt F i := by
    let : HasLimit (fiberArrows p i ⋙ StructuredArrow.proj i p ⋙ F) := hF i
    exact Functor.Initial.hasLimit_of_comp (fiberArrows p i)
  let G := p.pointwiseRightKanExtension F
  let α : p ⋙ G ⟶ F := p.pointwiseRightKanExtensionCounit F
  let E : Functor.RightExtension p F := Functor.RightExtension.mk G α
  refine ⟨E, fun i => ⟨?_⟩, ?_⟩
  · exact (Functor.Initial.isLimitWhiskerEquiv (fiberArrows p i) _).symm
      (p.pointwiseRightKanExtensionIsPointwiseRightKanExtension F i)
  · let c : Cone F := Cone.mk (limit G) (Functor.whiskerLeft p (limit.cone G).π ≫ α)
    refine ⟨c, ⟨?_⟩, ⟨Iso.refl _⟩⟩
    have : G.IsRightKanExtension α := inferInstanceAs
      ((p.pointwiseRightKanExtension F).IsRightKanExtension (p.pointwiseRightKanExtensionCounit F))
    refine
      { lift := fun s => limit.lift G (G.coneOfIsRightKanExtension α s)
        fac := ?_
        uniq := ?_ }
    · intro s j
      change limit.lift G (G.coneOfIsRightKanExtension α s) ≫
        (limit.π G (p.obj j) ≫ α.app j) = s.π.app j
      rw [← Category.assoc, limit.lift_π]
      exact G.liftOfIsRightKanExtension_fac_app α _ _ j
    · intro s m hm
      apply limit.hom_ext
      have hnat : (Functor.const I).map m ≫ (limit.cone G).π =
          (G.coneOfIsRightKanExtension α s).π := by
        apply G.hom_ext_of_isRightKanExtension α
        ext j
        simpa [Functor.coneOfIsRightKanExtension, c] using hm j
      intro i
      rw [limit.lift_π]
      exact NatTrans.congr_app hnat i
