import OMAStatements.S_mo_284165
import Mathlib

open OMA.S_mo_284165

private abbrev Pairs := Multiplicative (Lex (Fin 2 → ℤ))

private theorem not_cyclic : ¬ IsCyclic Pairs := by
  intro h
  rcases h.exists_generator with ⟨g, hg⟩
  rcases hg (Multiplicative.ofAdd (toLex ![1, 0])) with ⟨k, hk⟩
  rcases hg (Multiplicative.ofAdd (toLex ![0, 1])) with ⟨l, hl⟩
  let a : Fin 2 → ℤ := ofLex (Multiplicative.toAdd g)
  have hk₀ : k * a 0 = 1 := congrArg (fun x : Pairs => ofLex (Multiplicative.toAdd x) 0) hk
  have hl₀ : l * a 0 = 0 := congrArg (fun x : Pairs => ofLex (Multiplicative.toAdd x) 0) hl
  have hl₁ : l * a 1 = 1 := congrArg (fun x : Pairs => ofLex (Multiplicative.toAdd x) 1) hl
  have ha : a 0 ≠ 0 := by
    intro ha
    simp [ha] at hk₀
  have hl' : l = 0 := (mul_eq_zero.mp hl₀).resolve_right ha
  simp [hl'] at hl₁

private theorem not_free : ¬ IsFreeGroup Pairs := by
  rintro ⟨ι, ⟨b⟩⟩
  classical
  have hsub : Subsingleton ι := by
    constructor
    intro i j
    by_contra hij
    let f : ι → Equiv.Perm (Fin 3) := fun x =>
      if x = i then Equiv.swap 0 1 else Equiv.swap 1 2
    have hf := congrArg (FreeGroup.lift f)
      (show FreeGroup.of i * FreeGroup.of j = FreeGroup.of j * FreeGroup.of i by
        apply b.repr.symm.injective
        simp [mul_comm])
    simp only [map_mul, FreeGroup.lift_apply_of, f, if_neg (Ne.symm hij)] at hf
    have hneq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
        Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    exact hneq hf
  let : Subsingleton ι := hsub
  by_cases h : Nonempty ι
  · let : Unique ι := ⟨⟨h.some⟩, fun _ => Subsingleton.elim _ _⟩
    exact not_cyclic (isCyclic_of_surjective b.repr.symm.toMonoidHom b.repr.symm.surjective)
  · let : IsEmpty ι := not_nonempty_iff.mp h
    exact not_cyclic (isCyclic_of_surjective b.repr.symm.toMonoidHom b.repr.symm.surjective)

theorem OMA.solution : type_of% @OMA.S_mo_284165.main := by
  refine ⟨Pairs, Pairs, inferInstance, inferInstance, inferInstance, ⟨1⟩, ?_, ?_, ?_, not_free⟩
  · exact ⟨fun _ u v _ _ => le_total u v, fun u v => ⟨min u v, min_le_left _ _, min_le_right _ _⟩⟩
  · intro g u v
    change u ≤ v ↔ g * u ≤ g * v
    simp
  · intro g t h
    change g * t = t at h
    exact mul_right_cancel (h.trans (one_mul t).symm)
