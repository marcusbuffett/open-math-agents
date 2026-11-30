import OMAStatements.S_mo_336116
import Mathlib

open Set TopologicalSpace OMA.S_mo_336116
open scoped Topology

private lemma isOpen_k {Z : Type} {t : TopologicalSpace Z} (U : Set Z) :
    IsOpen[@compactlyGenerated.{0, 0} Z t] U ↔
      ∀ (P : CompHaus.{0}) (p : P → Z), Continuous[inferInstance, t] p →
        IsOpen (p ⁻¹' U) := by
  unfold compactlyGenerated
  rw [isOpen_coinduced, isOpen_sigma_iff]
  constructor
  · intro h P p hp
    exact h ⟨P, @ContinuousMap.mk P Z inferInstance t p hp⟩
  · rintro h ⟨P, p⟩
    exact h P p.toFun p.continuous

theorem OMA.solution : type_of% @OMA.S_mo_336116.main := by
  intro X Y _ _ _ hX
  have loc (P : CompHaus.{0}) : LocallyCompactSpace P := by
    let _ : WeaklyLocallyCompactSpace P := ⟨fun x ↦ ⟨univ, isCompact_univ, Filter.univ_mem⟩⟩
    let _ : R1Space P := T2Space.r1Space
    exact WeaklyLocallyCompactSpace.locallyCompactSpace
  have hforward (P : CompHaus.{0}) (p : P → C(X, Y)) (hp : Continuous[inferInstance, hausCompactOpen X Y] p) :
      Continuous p := by
    have htest (K : Set X) (hK : IsCompact K) (hT : T2Space K)
        (U : Set Y) (hU : IsOpen U) : IsOpen {a | MapsTo (p a) K U} :=
      continuous_generateFrom_iff.mp hp _ ⟨K, hK, hT, U, hU, rfl⟩
    let transpose (x : X) : C(P, Y) := ⟨fun a ↦ p a x, by
      rw [continuous_def]
      intro U hU
      have ht' : T2Space ({x} : Set X) := by
        refine ⟨fun a b hab ↦ (hab (Subtype.ext ?_)).elim⟩
        rw [mem_singleton_iff.mp a.property, mem_singleton_iff.mp b.property]
      convert htest {x} isCompact_singleton ht' U hU using 1
      ext a
      exact ⟨fun ha z hz ↦ mem_singleton_iff.mp hz ▸ ha, fun ha ↦ ha (mem_singleton _)⟩⟩
    have ht : Continuous transpose := by
      apply continuous_from_uCompactlyGeneratedSpace.{0}
      intro Q q
      let restrictP (a : P) : C(Q, Y) := (p a).comp q
      have hr : Continuous restrictP := by
        apply ContinuousMap.continuous_compactOpen.mpr
        intro K hK U hU
        have hT : T2Space (q '' K) := by
          let _ := hX Q q
          exact (Topology.IsEmbedding.inclusion (image_subset_range q K)).t2Space
        exact (show IsOpen {a | MapsTo (⇑(p a) ∘ ⇑q) K U} from
          by simpa only [mapsTo_image_iff] using htest (q '' K) (hK.image q.continuous) hT U hU)
      apply ContinuousMap.continuous_of_continuous_uncurry
      let _ : LocallyCompactSpace Q := loc Q
      have hjoint : Continuous (fun ab : P × Q ↦ restrictP ab.1 ab.2) :=
        ContinuousMap.continuous_uncurry_of_continuous ⟨restrictP, hr⟩
      exact hjoint.comp continuous_swap
    apply ContinuousMap.continuous_of_continuous_uncurry
    let _ : LocallyCompactSpace P := loc P
    exact (ContinuousMap.continuous_uncurry_of_continuous ⟨transpose, ht⟩).comp continuous_swap
  have hbackward (P : CompHaus.{0}) (p : P → C(X, Y)) (hp : Continuous p) :
      Continuous[inferInstance, hausCompactOpen X Y] p := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨K, hK, _, U, hU, rfl⟩
    exact ContinuousMap.continuous_compactOpen.mp hp K hK U hU
  apply TopologicalSpace.ext
  funext U
  apply propext
  rw [isOpen_k, isOpen_k]
  constructor
  · intro h P p hp
    exact h P p (hbackward P p hp)
  · intro h P p hp
    exact h P p (hforward P p hp)
