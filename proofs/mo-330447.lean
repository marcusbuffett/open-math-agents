import OMAStatements.S_mo_330447
import Mathlib

open OMA.S_mo_330447

open scoped DirectSum

variable {R : Type} [Ring R]

lemma top_fixed {τ : Assignment R}
    (hτ : ∀ {M N : ModuleCat R} (f : M →ₗ[R] N), Submodule.map f (τ M) ≤ τ N)
    {M N : ModuleCat R} (f : M →ₗ[R] N)
    (hf : Function.Surjective f) (hM : Fixed τ M) : Fixed τ N := by
  change τ M = ⊤ at hM
  have h := hτ f
  rw [hM, Submodule.map_top, LinearMap.range_eq_top.mpr hf] at h
  exact top_unique h

lemma trace_contains {P : ModuleCat R → Prop} {M : ModuleCat R} {S : Submodule R M}
    (hS : P (ModuleCat.of R S)) : S ≤ Trace P M :=
  le_iSup (fun (s : {S : Submodule R M // P (ModuleCat.of R S)}) => s.val) ⟨S, hS⟩

lemma trace_mem_class {P : ModuleCat R → Prop} (hP : ClosedClass P) (M : ModuleCat R) :
    P (ModuleCat.of R (Trace P M)) := by
  classical
  let I := {S : Submodule R M // P (ModuleCat.of R S)}
  let f : (⨁ i : I, (i.val : Type)) →ₗ[R] M :=
    DFinsupp.lsum ℕ (fun i : I => i.val.subtype)
  have hr : LinearMap.range f = Trace P M := by
    exact (Submodule.iSup_eq_range_dfinsupp_lsum (fun i : I => i.val)).symm
  have h := hP.1 (N := ModuleCat.of R f.range) f.rangeRestrict f.surjective_rangeRestrict
    (hP.2.1 (fun i : I => ModuleCat.of R i.val) (fun i => i.property))
  rwa [hr] at h

lemma trace_natural {P : ModuleCat R → Prop} (hP : ClosedClass P)
    {M N : ModuleCat R} (f : M →ₗ[R] N) :
    Submodule.map f (Trace P M) ≤ Trace P N := by
  change Submodule.map f (⨆ i : {S : Submodule R M // P (ModuleCat.of R S)}, i.val) ≤ _
  rw [Submodule.map_iSup]
  apply iSup_le
  intro i
  let g : i.val →ₗ[R] N := f.comp i.val.subtype
  have hr : LinearMap.range g = Submodule.map f i.val := by
    simp only [g, LinearMap.range_comp, Submodule.range_subtype]
  have hg := hP.1 (N := ModuleCat.of R g.range) g.rangeRestrict
    g.surjective_rangeRestrict i.property
  rw [hr] at hg
  exact trace_contains hg

theorem OMA.solution : type_of% @OMA.S_mo_330447.main := by
  intro R _
  constructor
  · intro τ hτ
    constructor
    · refine ⟨fun f hf hM => top_fixed hτ.1 f hf hM, ?_, ?_⟩
      · intro ι V hv
        classical
        let D := ModuleCat.of R (⨁ i, (V i : Type))
        change τ D = ⊤
        apply top_unique
        intro x _
        induction x using DirectSum.induction_on with
        | zero => exact (τ D).zero_mem
        | of i x =>
          have h := hτ.1 (M := V i) (N := D) (DirectSum.lof R ι (fun j => (V j : Type)) i)
          rw [show τ (V i) = ⊤ from hv i, Submodule.map_top] at h
          exact h ⟨x, rfl⟩
        | add x y hx hy => exact (τ D).add_mem (hx (Submodule.mem_top)) (hy (Submodule.mem_top))
      · intro M hm
        exact ⟨τ M, hτ.2.2 M hm, hτ.2.1 M⟩
    · funext M
      apply le_antisymm
      · apply iSup_le
        intro i
        have h := hτ.1 (M := ModuleCat.of R i.val) (N := M) i.val.subtype
        rw [show τ (ModuleCat.of R i.val) = ⊤ from i.property,
          Submodule.map_top, Submodule.range_subtype] at h
        exact h
      · exact trace_contains (hτ.2.1 M)
  · intro P hP
    have htop (M : ModuleCat R) (hM : P M) : Trace P M = ⊤ := by
      have hS := hP.1 (N := ModuleCat.of R (⊤ : Submodule R M)) (Submodule.topEquiv (R := R) (M := M)).symm.toLinearMap
        (Submodule.topEquiv (R := R) (M := M)).symm.surjective hM
      exact top_unique (trace_contains hS)
    constructor
    · refine ⟨trace_natural hP, fun M => htop _ (trace_mem_class hP M), ?_⟩
      intro M hm h
      obtain ⟨S, hS, hSP⟩ := hP.2.2 M hm
      exact hS (le_bot_iff.mp (h ▸ trace_contains hSP))
    · funext M
      apply propext
      constructor
      · intro h
        have e : Trace P M ≃ₗ[R] M :=
          (LinearEquiv.ofEq _ _ h).trans Submodule.topEquiv
        exact hP.1 (M := ModuleCat.of R (Trace P M)) (N := M) e.toLinearMap e.surjective (trace_mem_class hP M)
      · exact htop M
