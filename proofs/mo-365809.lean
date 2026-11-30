import OMAStatements.S_mo_365809

open OMA.S_mo_365809
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_365809.main := by
  constructor
  · intro A B _ _ f b
    let z := zpowersHom B b
    refine ⟨Monoid.Coprod.lift f z, ⟨Monoid.Coprod.lift_comp_inl _ _, by simp [z]⟩, ?_⟩
    intro g hg
    have hright : g.comp Monoid.Coprod.inr = z := by
      apply (zpowersHom B).symm.injective
      simpa [z] using hg.2
    exact Monoid.Coprod.lift_unique hg.1 hright
  · intro R A B _ _ _ _ _ f b
    let br : R →ₗ[R] B := LinearMap.toSpanSingleton R B b
    refine ⟨f.coprod br, ⟨?_, ?_⟩, ?_⟩
    · ext a
      simp [br]
    · simp [br]
    · intro g hg
      apply DFunLike.ext
      rintro ⟨a, r⟩
      have ha : g (a, 0) = f a := DFunLike.congr_fun hg.1 a
      have hr : g (0, r) = r • b := by
        calc
          g (0, r) = g (r • (0, 1)) := by simp
          _ = r • b := by rw [map_smul, hg.2]
      calc
        g (a, r) = g (a, 0) + g (0, r) := by
          rw [← map_add]
          simp
        _ = (f.coprod br) (a, r) := by simp [ha, hr, br]
