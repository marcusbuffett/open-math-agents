import OMAStatements.S_arxiv_2407_20169

open OMA.S_arxiv_2407_20169

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_20169.main := by
  intro d n _ K _
  classical
  constructor
  · intro h colour hcolour
    by_contra! hsmall
    let E := (Fin d → ℝ) × ℝ
    let F (i : Fin n) : Set E :=
      {p | ∀ x ∈ K i, if colour i then p.1 ⬝ᵥ x < p.2 else p.2 < p.1 ⬝ᵥ x}
    have hconv (i : Fin n) : Convex ℝ (F i) := by
      intro p hp q hq a b ha hb hab x hx
      have hpx := hp x hx
      have hqx := hq x hx
      change (if colour i then (a • p.1 + b • q.1) ⬝ᵥ x < a * p.2 + b * q.2
        else a * p.2 + b * q.2 < (a • p.1 + b • q.1) ⬝ᵥ x)
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
      rcases Bool.eq_false_or_eq_true (colour i) with hi | hi
      · simp only [hi] at hpx hqx ⊢
        by_cases hapos : 0 < a
        · exact add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hpx hapos) (mul_le_mul_of_nonneg_left hqx.le hb)
        · exact add_lt_add_of_le_of_lt
            (mul_le_mul_of_nonneg_left hpx.le ha) (mul_lt_mul_of_pos_left hqx (by linarith))
      · simp only [hi] at hpx hqx ⊢
        by_cases hapos : 0 < a
        · exact add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hpx hapos) (mul_le_mul_of_nonneg_left hqx.le hb)
        · exact add_lt_add_of_le_of_lt
            (mul_le_mul_of_nonneg_left hpx.le ha) (mul_lt_mul_of_pos_left hqx (by linarith))
    have hdim : Module.finrank ℝ E + 1 = d + 2 := by
      simp [E, Module.finrank_prod]
    have hnonempty := Convex.helly_theorem' (𝕜 := ℝ) (F := F) (s := Finset.univ)
      (fun i _ => hconv i) (fun s _ hs => by
        obtain ⟨a, b, hab⟩ := hsmall s (hdim ▸ hs)
        exact ⟨(a, b), Set.mem_iInter₂.mpr hab⟩)
    obtain ⟨⟨a, b⟩, hab⟩ := hnonempty
    exact h colour hcolour ⟨a, b, Set.mem_iInter₂.mp hab⟩
  · intro h colour hcolour
    obtain ⟨s, _, hs⟩ := h colour hcolour
    rintro ⟨a, b, hab⟩
    exact hs ⟨a, b, fun i _ => hab i (Finset.mem_univ i)⟩
