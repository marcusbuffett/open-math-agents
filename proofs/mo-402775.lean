import OMAStatements.S_mo_402775

open OMA.S_mo_402775
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_402775.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M _ _ S
    have hs : preserves S (setStabilizer S : Subgroup G) :=
      fun _ hg x hx => (hg x).2 hx
    have hmax (H : Subgroup G) (hH : preserves S H) : H ≤ setStabilizer S := by
      intro g hg x
      constructor
      · intro hx
        simpa [smul_smul] using hH g⁻¹ (H.inv_mem hg) (g • x) hx
      · exact hH g hg x
    refine ⟨hs, hmax, ⟨?_, fun h => ⟨_, hs, h⟩⟩⟩
    intro ⟨H, hH, h⟩ x hx y hy
    obtain ⟨g, hg, hxy⟩ := h x hx y hy
    exact ⟨g, hmax H hH hg, hxy⟩
  · intro G M N _ _ _ h f hf b
    refine ⟨MulAction.stabilizer G b, ?_, ?_⟩
    · intro g hg x hx
      have hx' : f x = b := hx
      change f (g • x) = b
      rw [hf, hx']
      exact hg
    · intro x hx y hy
      have hx' : f x = b := hx
      have hy' : f y = b := hy
      obtain ⟨g, hg⟩ := h x y
      refine ⟨g, ?_, hg⟩
      change g • b = b
      calc
        g • b = g • f x := by rw [hx']
        _ = b := by rw [← hf, hg, hy']
  · rintro ⟨H, hH, htrans⟩
    have hx : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hy : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨g, hg, heq⟩ := htrans _ hx _ hy
    have hgy := (hH g hg _ hy).2
    linarith
