import OMAStatements.S_mo_429513

open ContinuousMap

open OMA.S_mo_429513

private theorem dominates_of_retract {X Y A : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
    (e : HomotopyEquiv X Y) (r : C(Y, A)) (s : C(A, Y))
    (hrs : r.comp s = ContinuousMap.id A) : Dominates X A := by
  refine ⟨r.comp e.toFun, e.invFun.comp s, ?_⟩
  have h := (Homotopic.refl r).comp (e.right_inv.comp (Homotopic.refl s))
  simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp, hrs] using h

private theorem nat_splits (A : Type) [TopologicalSpace A] (h : Dominates ℕ A) :
    Nonempty (HomotopyEquiv ℕ (A × ℕ)) := by
  obtain ⟨f, g, hfg⟩ := h
  let R := Set.range g
  let gR : C(A, R) := ⟨fun a => ⟨g a, a, rfl⟩, g.continuous.subtype_mk _⟩
  let fR : C(R, A) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hgf (a : A) : g (f (g a)) = g a := by
    obtain ⟨H⟩ := hfg
    have hc : Continuous (fun t : unitInterval => g (H (t, a))) :=
      g.continuous.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    simpa using TotallyDisconnectedSpace.eq_of_continuous _ hc 0 1
  have hR : gR.comp fR = ContinuousMap.id R := by
    apply ContinuousMap.ext
    rintro ⟨_, a, rfl⟩
    apply Subtype.ext
    change g (f (g a)) = g a
    exact hgf a
  let e : HomotopyEquiv R A :=
    ⟨fR, gR, hR ▸ Homotopic.refl _, hfg⟩
  classical
  let r₀ : R := ⟨g (f 0), f 0, rfl⟩
  let i : ℕ ↪ R × ℕ := ⟨fun n => (r₀, n), fun _ _ hn => congrArg Prod.snd hn⟩
  let j : R × ℕ ↪ ℕ :=
    ⟨fun p => Nat.pair p.1.val p.2, fun x y hxy => by
      have hp := Nat.pair_eq_pair.mp hxy
      exact Prod.ext (Subtype.ext hp.1) hp.2⟩
  let b : ℕ ≃ R × ℕ := (Function.Embedding.antisymm i j).some
  exact ⟨(Homeomorph.ofDiscrete b).toHomotopyEquiv.trans
    (e.prodCongr (ContinuousMap.HomotopyEquiv.refl ℕ))⟩

theorem OMA.solution : type_of% @OMA.S_mo_429513.main := by
  refine ⟨ℕ, inferInstance, ?_, ?_⟩
  · intro h
    let := h
    exact Nat.zero_ne_one (subsingleton_of_preconnected_totallyDisconnected.elim 0 1)
  · intro A _tA
    constructor
    · intro h
      exact Or.inl ⟨ℕ, inferInstance, nat_splits A h⟩
    · rintro (⟨B, tB, ⟨e⟩⟩ | ⟨B, tB, a, b, ⟨e⟩⟩)
      · let s : C(A, A × B) := (ContinuousMap.id A).prodMk (ContinuousMap.const A (e 0).2)
        exact dominates_of_retract e ContinuousMap.fst s rfl
      · let p : A ⊕ B → A := Sum.elim id (fun _ => a)
        have hp (x y : A ⊕ B) (h : x = Sum.inl a ∧ y = Sum.inr b) : p x = p y := by
          rw [h.1, h.2]
          rfl
        let r : C(Wedge A B a b, A) :=
          ⟨Quot.lift p hp, continuous_quot_lift hp (continuous_sumElim.mpr ⟨continuous_id,
            continuous_const⟩)⟩
        let s : C(A, Wedge A B a b) :=
          ⟨fun x => Quot.mk _ (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩
        exact dominates_of_retract e r s rfl
