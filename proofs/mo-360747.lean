import OMAStatements.S_mo_360747
import Mathlib

open OMA.S_mo_360747
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_360747.main := by
  intro L R _ _ E w p b v M
  have feasible :
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) ↔
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) →
        bit (b e) + bit (b f) ≤ 1 := by
    constructor
    · intro h e he f hf hne hmeet
      cases heb : b e <;> cases hfb : b f <;> simp [bit]
      have hsep := h e (Finset.mem_filter.mpr ⟨he, heb⟩) f
        (Finset.mem_filter.mpr ⟨hf, hfb⟩) hne
      exact (hmeet.elim hsep.1 hsep.2).elim
    · intro h e he f hf hne
      obtain ⟨he, heb⟩ := Finset.mem_filter.mp he
      obtain ⟨hf, hfb⟩ := Finset.mem_filter.mp hf
      have no (hmeet : e.1 = f.1 ∨ e.2 = f.2) : False := by
        have hh := h e he f hf hne hmeet
        norm_num [bit, heb, hfb] at hh
      exact ⟨fun h => no (.inl h), fun h => no (.inr h)⟩
  have aux (e f : L × R) (y : ℝ) :
      (0 ≤ y ∧ y ≤ bit (b e) ∧ y ≤ bit (b f) ∧ bit (b e) + bit (b f) - 1 ≤ y) ↔
        y = bit (b e) * bit (b f) := by
    cases heb : b e <;> cases hfb : b f <;> simp [bit] <;>
      constructor <;> intro h <;> grind
  have expand :
      (∑ e ∈ M, w e) + (∑ e ∈ M, ∑ f ∈ M.erase e, p e f) =
      (∑ e ∈ E, w e * bit (b e)) +
        (∑ e ∈ E, ∑ f ∈ E.erase e, p e f * (bit (b e) * bit (b f))) := by
    have hem (e : L × R) : M.erase e = (E.erase e).filter (fun f => b f = true) := by
      ext f
      simp only [M, Finset.mem_erase, Finset.mem_filter]
      tauto
    congr 1
    · change (∑ e ∈ E.filter (fun e => b e = true), w e) = _
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun e _ => by cases h : b e <;> simp [bit]
    · change (∑ e ∈ E.filter (fun e => b e = true), ∑ f ∈ M.erase e, p e f) = _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      rw [hem, Finset.sum_filter]
      cases h : b e
      · simp [bit]
      · simp only [bit, if_true, one_mul]
        exact Finset.sum_congr rfl fun f _ => by cases hf : b f <;> simp [hf]
  constructor
  · rintro ⟨hfit, hv⟩
    exact ⟨feasible.mp hfit, fun e f => bit (b e) * bit (b f),
      fun e _ f _ => (aux e f _).2 rfl, hv.trans expand⟩
  · rintro ⟨hfit, y, hy, hv⟩
    refine ⟨feasible.mpr hfit, ?_⟩
    rw [hv, expand]
    congr 1
    exact Finset.sum_congr rfl fun e he =>
      Finset.sum_congr rfl fun f hf => by rw [(aux e f _).1 (hy e he f hf)]
