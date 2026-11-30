import OMAStatements.S_mo_393061
import Mathlib

open OMA.S_mo_393061

theorem OMA.solution : type_of% @OMA.S_mo_393061.main := by
  constructor
  · intro e
    constructor
    · intro he
      let q : Fin 5 → ℕ := fun i => if i = 0 then e i else e i / 2
      let r : Fin 5 → Fin 2 :=
        fun i => if i = 0 then 0 else ⟨e i % 2, Nat.mod_lt _ (by decide)⟩
      have hdecomp : ∀ i, e i = primary q i + (r i).val := by
        intro i
        by_cases h : i = 0
        · simp [primary, q, r, h]
        · simp [primary, q, r, h]
          omega
      have hr : r ∈ residue := by
        simp only [residue, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp [r], ?_⟩
        have h₁ := hdecomp 1
        have h₂ := hdecomp 2
        have h₃ := hdecomp 3
        have h₄ := hdecomp 4
        simp only [primary, Fin.reduceEq, if_false] at h₁ h₂ h₃ h₄
        simp only [weight, Nat.even_iff] at he ⊢
        omega
      refine ⟨(q, r), ⟨hr, hdecomp⟩, ?_⟩
      rintro ⟨q', r'⟩ ⟨hr', h'⟩
      have hr'₀ : r' 0 = 0 := (Finset.mem_filter.mp hr').2.1
      apply Prod.ext
      · funext i
        change q' i = q i
        have ha := hdecomp i
        have hb := h' i
        have hc := (r i).isLt
        have hd := (r' i).isLt
        by_cases hi : i = 0
        · subst i
          simpa [primary, r, hr'₀] using hb.symm.trans ha
        · simp only [primary, hi, if_false] at ha hb
          omega
      · funext i
        apply Fin.ext
        change (r' i).val = (r i).val
        have ha := hdecomp i
        have hb := h' i
        have hc := (r i).isLt
        have hd := (r' i).isLt
        by_cases hi : i = 0
        · subst i
          simp [r, hr'₀]
        · simp only [primary, hi, if_false] at ha hb
          omega
    · rintro ⟨⟨q, r⟩, ⟨hr, hd⟩, _⟩
      have he := (Finset.mem_filter.mp hr).2.2
      have h₁ := hd 1
      have h₂ := hd 2
      have h₃ := hd 3
      have h₄ := hd 4
      simp only [primary, Fin.reduceEq, if_false] at h₁ h₂ h₃ h₄
      simp only [weight, Nat.even_iff] at he ⊢
      omega
  · decide
