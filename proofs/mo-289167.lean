import OMAStatements.S_mo_289167

open OMA.S_mo_289167
open scoped BigOperators

open CategoryTheory ConcreteCategory

theorem OMA.solution : type_of% @OMA.S_mo_289167.main := by
  intro R _ _ _ _ h
  obtain ⟨e⟩ := h
  let X : TopModuleCat R := by
    letI : TopologicalSpace (ℕ → R) := ⊥
    letI : DiscreteTopology (ℕ → R) := ⟨rfl⟩
    letI : ContinuousAdd (ℕ → R) := ⟨continuous_of_discreteTopology⟩
    letI : ContinuousSMul R (ℕ → R) := by
      refine ⟨continuous_of_discreteTopology⟩
    exact TopModuleCat.of R (ℕ → R)
  let Y : TopModuleCat R := TopModuleCat.of R (ℕ → R)
  let φ := @ContinuousLinearMap.mk R R _ _ (RingHom.id R)
    (ℕ → R) X.topologicalSpace _ (ℕ → R) Y.topologicalSpace _ _ _
    LinearMap.id continuous_bot
  let f : X ⟶ Y := ConcreteCategory.ofHom φ
  have hf : ∀ x : ℕ → R, f x = x := fun _ => rfl
  have : Mono f := ConcreteCategory.mono_of_injective f (by
    intro x y hxy
    exact hxy)
  have : Epi f := ConcreteCategory.epi_of_surjective f (fun y => ⟨y, hf y⟩)
  have : IsIso (e.functor.map (X := X) (Y := Y) f) := by
    exact @isIso_of_mono_of_epi (ModuleCat R) _ _ _ _ (e.functor.map f)
      inferInstance inferInstance
  have : IsIso f := isIso_of_reflects_iso f e.functor
  have hright (y : Y) : inv f y = y := by
    have hv := congrArg (fun g : Y ⟶ Y => g y) (IsIso.inv_hom_id f)
    exact hv
  have hcont := @ContinuousLinearMap.continuous R R _ _ (RingHom.id R)
    (ℕ → R) Y.topologicalSpace _ (ℕ → R) X.topologicalSpace _ _ _ (inv f).hom
  change @Continuous (ℕ → R) (ℕ → R) _ ⊥ (fun x => inv f x) at hcont
  rw [show (fun x : ℕ → R => inv f x) = id from funext hright] at hcont
  have hopen₀ : @IsOpen (ℕ → R) ⊥ ({0} : Set (ℕ → R)) := trivial
  have hopen : IsOpen ({0} : Set (ℕ → R)) := by
    simpa only [Set.preimage_id] using
      (@Continuous.isOpen_preimage (ℕ → R) (ℕ → R) _ ⊥ id hcont _ hopen₀)
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hopen 0 (Set.mem_singleton _)
  obtain ⟨j, hj⟩ := Finset.exists_notMem I
  let z : ℕ → R := Function.update 0 j 1
  have hz : z ∈ (↑I : Set ℕ).pi V := by
    intro i hi
    have hij : i ≠ j := fun eq => hj (eq ▸ hi)
    simpa [z, Function.update_of_ne hij] using (hV i hi).2
  have hz0 : z = 0 := hsub hz
  have hh := congrFun hz0 j
  simp [z] at hh
