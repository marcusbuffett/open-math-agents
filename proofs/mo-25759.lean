import OMAStatements.S_mo_25759

open OMA.S_mo_25759
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_25759.main := by
  intro V G x y
  constructor
  · rintro ⟨w⟩ s t h
    have hadj (u v : V) (huv : G.Adj u v) : s u - t u = s v - t v := by
      have he := h huv
      simp only [one_div] at he
      have hexp := Real.exp_injective (add_left_cancel (inv_injective he))
      linarith
    have hwalk {u v : V} (w : G.Walk u v) : s u - t u = s v - t v := by
      induction w with
      | nil => rfl
      | @cons u v z huv w ih => exact (hadj u v huv).trans ih
    linarith [hwalk w]
  · intro h
    by_contra hxy
    classical
    let s (v : V) : ℝ := if G.Reachable x v then 1 else 0
    have hs (u v : V) (huv : G.Adj u v) : s u = s v := by
      have hr : G.Reachable x u ↔ G.Reachable x v :=
        ⟨fun h ↦ h.trans huv.reachable, fun h ↦ h.trans huv.symm.reachable⟩
      simp only [s, hr]
    have hobs : ∀ ⦃u v⦄, G.Adj u v →
        1 / (1 + Real.exp (s v - s u)) =
          1 / (1 + Real.exp ((0 : V → ℝ) v - (0 : V → ℝ) u)) := by
      intro u v huv
      rw [hs u v huv]
      simp
    have := h s 0 hobs
    norm_num [s, hxy, SimpleGraph.Reachable.refl] at this
