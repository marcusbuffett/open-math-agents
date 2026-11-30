import OMAStatements.S_mo_430232

open OMA.S_mo_430232
open scoped BigOperators

private theorem evalWord_append {α G : Type*} [Group G] (letter : α → G)
    (x y : List α) :
    evalWord letter (x ++ y) = evalWord letter x * evalWord letter y := by
  simp [evalWord]

theorem OMA.solution : type_of% @OMA.S_mo_430232.main := by
  classical
  intro α G _ _ letter hgen
  constructor
  · rintro ⟨σ, _, M, hM⟩
    choose w hw using hgen
    apply Finite.of_injective (fun g : G => M.eval (w g))
    intro g h he
    have hword : w g ++ w g⁻¹ ∈ M.accepts := by
      rw [hM]
      change evalWord letter (w g ++ w g⁻¹) = 1
      simp [evalWord_append, hw]
    have hword' : w h ++ w g⁻¹ ∈ M.accepts := by
      simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom, List.foldl_append] at he hword ⊢
      rwa [← he]
    rw [hM] at hword'
    change evalWord letter (w h ++ w g⁻¹) = 1 at hword'
    rw [evalWord_append, hw, hw, mul_inv_eq_one] at hword'
    exact hword'.symm
  · intro hG
    let := Fintype.ofFinite G
    let M : DFA α G :=
      { step := fun g a => g * letter a
        start := 1
        accept := {1} }
    have hrun (g : G) (w : List α) : M.evalFrom g w = g * evalWord letter w := by
      induction w generalizing g with
      | nil => simp [evalWord]
      | cons a w ih => simp [M, evalWord, ih, mul_assoc]
    apply Language.isRegular_iff.mpr
    refine ⟨G, inferInstance, M, ?_⟩
    ext w
    change M.evalFrom 1 w ∈ ({1} : Set G) ↔ evalWord letter w = 1
    simp [hrun]
