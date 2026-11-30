import OMAStatements.S_mo_218327
import Mathlib

open OMA.S_mo_218327

open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_218327.main := by
  intro Y X _ _ _ f x r hr hex
  obtain ⟨h, h₀, h₁⟩ := hex
  let i : C(fiber f x, homotopyFiber f x) :=
    ⟨fun y => ⟨(y.val, ContinuousMap.const I x), ⟨y.property.symm, rfl⟩⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  let p : C(homotopyFiber f x, fiber f x) :=
    ⟨fun y => r y.val.1, r.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩
  refine ⟨⟨i, p, ?_, ?_⟩, fun _ => rfl⟩
  · have hpi : p.comp i = ContinuousMap.id _ := ContinuousMap.ext hr
    rw [hpi]
  · let curve (a : I × homotopyFiber f x) (t : I) : X :=
      (a.1 : ℝ) • a.2.val.2 t +
        (1 - (t : ℝ)) • (f (h (a.1, a.2.val.1)) - (a.1 : ℝ) • f a.2.val.1) +
        ((t : ℝ) * (1 - (a.1 : ℝ))) • x
    have hc : Continuous (Function.uncurry curve) := by
      unfold Function.uncurry curve
      fun_prop
    let path (a : I × homotopyFiber f x) : C(I, X) :=
      ⟨curve a, hc.comp (continuous_const.prodMk continuous_id)⟩
    have hp : Continuous path := ContinuousMap.continuous_of_continuous_uncurry path hc
    have endpoints (a : I × homotopyFiber f x) :
        path a 0 = f (h (a.1, a.2.val.1)) ∧ path a 1 = x := by
      change curve a 0 = _ ∧ curve a 1 = _
      constructor
      · simp [curve, a.2.property.1]
      · simp [curve, a.2.property.2, ← add_smul]
    refine ⟨{ toFun := fun a => ⟨(h (a.1, a.2.val.1), path a), endpoints a⟩
              continuous_toFun := ((h.continuous.comp
                (continuous_fst.prodMk (continuous_fst.comp
                  (continuous_subtype_val.comp continuous_snd)))).prodMk hp).subtype_mk _
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro y
      apply Subtype.ext
      refine Prod.ext (h₀ _) (ContinuousMap.ext fun t => ?_)
      change curve (0, y) t = x
      simp [curve, h₀, (r y.val.1).property, ← add_smul]
    · intro y
      apply Subtype.ext
      refine Prod.ext (h₁ _) (ContinuousMap.ext fun t => ?_)
      change curve (1, y) t = y.val.2 t
      simp [curve, h₁]
