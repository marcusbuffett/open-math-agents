import OMAStatements.S_mo_132289

open OMA.S_mo_132289
open scoped BigOperators

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_132289.main := by
  constructor
  · intro S X s U _
    constructor
    · rintro ⟨lift, rfl⟩ _ ⟨x, rfl⟩
      exact (lift x).property
    · intro hs
      have h : Set.range s ⊆ Set.range U.ι := by simpa using hs
      exact ⟨IsOpenImmersion.lift U.ι s h, IsOpenImmersion.lift_fac _ _ _⟩
  · let Y := Spec (CommRingCat.of (ZMod 2))
    let F : ℕ → Scheme := fun _ => Y
    let X := ∐ F
    refine ⟨X, X, 𝟙 X, 𝟙 X, inferInstance, by simp, ?_⟩
    rintro ⟨U, hU, lift, hlift⟩
    have : U = ⊤ := by
      apply top_unique
      intro x _
      have hx := congrArg (fun g : X ⟶ X => g x) hlift
      change (lift x).val = x at hx
      rw [← hx]
      exact (lift x).property
    subst U
    have : CompactSpace X := ⟨hU.isCompact⟩
    let e := sigmaMk F
    have : CompactSpace (Σ i, F i) := e.symm.compactSpace
    have hf : Function.Surjective (Sigma.fst : (Σ i, F i) → ℕ) :=
      fun i => ⟨⟨i, Classical.choice (inferInstanceAs (Nonempty (PrimeSpectrum (ZMod 2))))⟩, rfl⟩
    have : CompactSpace ℕ := hf.compactSpace (continuous_sigma fun _ => continuous_const)
    have : Finite ℕ := finite_of_compact_of_discrete
    exact not_finite ℕ
