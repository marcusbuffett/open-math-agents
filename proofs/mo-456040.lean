import OMAStatements.S_mo_456040
import Mathlib

open CategoryTheory Simplicial Opposite OMA.S_mo_456040

private def realizationMap {S T : SSet} (f : S ⟶ T) : Realization S → Realization T :=
  Quot.map (fun p => ⟨p.1, f.app _ p.2.1, p.2.2⟩) (by
    intro p q h
    cases h with
    | reindex n m g c a =>
      have hn : f.app _ (S.map g.op c) = T.map g.op (f.app _ c) :=
        ConcreteCategory.congr_hom (f.naturality g.op) c
      rw [hn]
      exact Gluing.reindex n m g (f.app _ c) a)

private theorem continuous_realizationMap {S T : SSet} (f : S ⟶ T) :
    Continuous (realizationMap f) := by
  change @Continuous _ _ (⨆ n, ⨆ c : S.obj (op (SimplexCategory.mk n)),
    TopologicalSpace.coinduced (chart S n c) inferInstance) _ _
  rw [continuous_iSup_dom]
  intro n
  rw [continuous_iSup_dom]
  intro c
  apply continuous_coinduced_dom.mpr
  change Continuous (chart T n (f.app _ c))
  apply continuous_iff_coinduced_le.mpr
  change _ ≤ ⨆ (n : ℕ), ⨆ c : T.obj (op (SimplexCategory.mk n)),
    TopologicalSpace.coinduced (chart T n c) inferInstance
  exact (le_iSup (fun c : T.obj (op (SimplexCategory.mk n)) =>
    TopologicalSpace.coinduced (chart T n c) inferInstance) (f.app _ c)).trans
      (le_iSup (fun (k : ℕ) => ⨆ d : T.obj (op (SimplexCategory.mk k)),
        TopologicalSpace.coinduced (chart T k d) inferInstance) n)

private def realizationHomeomorph {S T : SSet} (e : S ≅ T) : Realization S ≃ₜ Realization T where
  toFun := realizationMap e.hom
  invFun := realizationMap e.inv
  left_inv := by
    intro q
    refine Quot.inductionOn q ?_
    rintro ⟨n, c, a⟩
    change chart S n (e.inv.app _ (e.hom.app _ c)) a = chart S n c a
    rw [e.hom_inv_id_app_apply]
  right_inv := by
    intro q
    refine Quot.inductionOn q ?_
    rintro ⟨n, c, a⟩
    change chart T n (e.hom.app _ (e.inv.app _ c)) a = chart T n c a
    rw [e.inv_hom_id_app_apply]
  continuous_toFun := continuous_realizationMap e.hom
  continuous_invFun := continuous_realizationMap e.inv

theorem OMA.solution : type_of% @OMA.S_mo_456040.main := by
  constructor
  · intro P _
    let e : nerve P ≅ chains P :=
      NatIso.ofComponents (fun _ => OrderHom.equivFunctor.symm.toIso) (by
        intro X Y f
        ext c
        rfl)
    exact ⟨⟨e⟩, ⟨realizationHomeomorph e⟩⟩
  · intro P _ n c
    exact PartialOrder.mem_nerve_nonDegenerate_iff_strictMono c
