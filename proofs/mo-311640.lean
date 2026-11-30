import OMAStatements.S_mo_311640
import Mathlib

open LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_311640.main := by
  intro E F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hfc hgc hfr hgr hgf
  dsimp only
  let W := (range f).comap (ker g).subtype
  let H₀ := ker f
  let H₁ := (ker g) ⧸ W
  let H₂ := G ⧸ range g
  intro h₀ h₁ h₂
  have hW : IsClosed (W : Set (ker g)) := hfr.preimage continuous_subtype_val
  obtain ⟨p₀, p₀_spec⟩ := Submodule.ClosedComplemented.of_finiteDimensional H₀
  obtain ⟨Q₁, hQ₁⟩ := (Submodule.ClosedComplemented.of_finiteDimensional_quotient hW).exists_isTopCompl
  obtain ⟨Q₂, hQ₂⟩ := (Submodule.ClosedComplemented.of_finiteDimensional_quotient hgr).exists_isTopCompl
  let e₁ := W.quotientEquivOfIsTopCompl Q₁ hQ₁
  let e₂ := (range g).quotientEquivOfIsTopCompl Q₂ hQ₂
  let s₁ : H₁ →L[ℝ] ker g := Q₁.subtypeL.comp e₁.toContinuousLinearMap
  let s₂ : H₂ →L[ℝ] G := Q₂.subtypeL.comp e₂.toContinuousLinearMap
  have s₁_spec (x : H₁) : W.mkQ (s₁ x) = x := by
    change W.mkQ (e₁ x).1 = x
    rw [← Submodule.quotientEquivOfIsTopCompl_symm_apply hQ₁]
    exact e₁.symm_apply_apply x
  have s₂_spec (x : H₂) : (range g).mkQ (s₂ x) = x := by
    change (range g).mkQ (e₂ x).1 = x
    rw [← Submodule.quotientEquivOfIsTopCompl_symm_apply hQ₂]
    exact e₂.symm_apply_apply x
  let d₁ : E × H₁ →ₗ[ℝ] F × (H₀ × H₂) :=
    (f.coprod ((ker g).subtype.comp s₁.toLinearMap)).prod ((p₀.toLinearMap.comp (LinearMap.fst ℝ E H₁)).prod 0)
  let d₂ : F × (H₀ × H₂) →ₗ[ℝ] G :=
    g.coprod (s₂.toLinearMap.comp (LinearMap.snd ℝ H₀ H₂))
  have hd₁ (x : E) (h : H₁) : d₁ (x, h) = (f x + (s₁ h).1, p₀ x, 0) := rfl
  have hd₂ (y : F) (a : H₀) (b : H₂) : d₂ (y, a, b) = g y + s₂ b := rfl
  have fq (x : E) : W.mkQ ⟨f x, hgf x⟩ = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨x, rfl⟩
  refine ⟨d₁, d₂, fun x => ?_, fun y => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hd₁]
  · rw [show (y, (0 : H₀ × H₂)) = (y, 0, 0) by rfl, hd₂]
    simp
  · apply (injective_iff_map_eq_zero d₁).mpr
    rintro ⟨x, h⟩ hx
    rw [hd₁] at hx
    have hx₁ : f x + (s₁ h).1 = 0 := congrArg Prod.fst hx
    have hx₀ : p₀ x = 0 := congrArg (fun a : F × (H₀ × H₂) => a.2.1) hx
    have hsum : (⟨f x, hgf x⟩ : ker g) + s₁ h = 0 := Subtype.ext hx₁
    have hh := congrArg (W.mkQ : ker g → H₁) hsum
    rw [map_add, fq, s₁_spec, zero_add, map_zero] at hh
    subst h
    have hfx : f x = 0 := by simpa using hx₁
    have hzero : (⟨x, hfx⟩ : H₀) = 0 := (p₀_spec ⟨x, hfx⟩).symm.trans hx₀
    exact Prod.ext (congrArg Subtype.val hzero) rfl
  · rintro ⟨y, a, b⟩
    rw [hd₂]
    constructor
    · intro hy
      have hb := congrArg ((range g).mkQ : G → H₂) hy
      have hgy : (range g).mkQ (g y) = 0 := by
        rw [← mem_ker, Submodule.ker_mkQ]
        exact ⟨y, rfl⟩
      rw [map_add, hgy, s₂_spec, zero_add, map_zero] at hb
      subst b
      have hcy : g y = 0 := by simpa using hy
      let cy : ker g := ⟨y, hcy⟩
      let h := W.mkQ cy
      have hw : cy - s₁ h ∈ W := by
        have hz : W.mkQ (cy - s₁ h) = 0 := by rw [map_sub, s₁_spec]; exact sub_self _
        exact (Submodule.Quotient.mk_eq_zero W).mp hz
      obtain ⟨x, hx⟩ : ∃ x, f x = y - (s₁ h).1 := hw
      let x' : E := x + (a - p₀ x).1
      have hfx : f x' = f x := by
        rw [show x' = x + (a - p₀ x).1 from rfl, map_add]
        exact add_eq_left.mpr (a - p₀ x).2
      have hp : p₀ x' = a := by
        rw [show x' = x + (a - p₀ x).1 from rfl, map_add, p₀_spec]
        abel
      refine ⟨(x', h), ?_⟩
      rw [hd₁, hfx, hx, hp, sub_add_cancel]
    · rintro ⟨⟨x, h⟩, hxh⟩
      rw [hd₁] at hxh
      have hy := congrArg (Prod.fst : F × (H₀ × H₂) → F) hxh
      have hb := congrArg (fun z : F × (H₀ × H₂) => z.2.2) hxh
      change f x + (s₁ h).1 = y at hy
      change 0 = b at hb
      rw [← hy, ← hb, map_add, map_zero, hgf, (s₁ h).2, add_zero, add_zero]
  · intro z
    let q := (range g).mkQ z
    have hz : z - s₂ q ∈ range g := by
      have hz' : (range g).mkQ (z - s₂ q) = 0 := by rw [map_sub, s₂_spec]; exact sub_self _
      exact (Submodule.Quotient.mk_eq_zero (range g)).mp hz'
    obtain ⟨y, hy⟩ := hz
    refine ⟨(y, 0, q), ?_⟩
    rw [hd₂, hy, sub_add_cancel]
  · have h : (d₁ : E × H₁ → F × (H₀ × H₂)) =
        fun z => (f z.1 + (s₁ z.2).1, p₀ z.1, 0) := by
      funext z
      exact hd₁ z.1 z.2
    rw [h]
    exact ((hfc.comp continuous_fst).add
      (continuous_subtype_val.comp (s₁.continuous.comp continuous_snd))).prodMk
      ((p₀.continuous.comp continuous_fst).prodMk continuous_const)
  · have h : (d₂ : F × (H₀ × H₂) → G) =
        fun z => g z.1 + s₂ z.2.2 := by
      funext z
      exact hd₂ z.1 z.2.1 z.2.2
    rw [h]
    exact (hgc.comp continuous_fst).add (s₂.continuous.comp (continuous_snd.comp continuous_snd))
