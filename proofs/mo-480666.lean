import OMAStatements.S_mo_480666
import Mathlib

open OMA.S_mo_480666

theorem OMA.solution : type_of% @OMA.S_mo_480666.main := by
  refine ⟨?_, ?_⟩
  · intro E V _ _ v e
    have h : (∀ F : V →ₗ[ℝ] ℝ, F (v e) = 0) ↔ v e = 0 := by
      constructor
      · intro h
        let b := Module.Basis.ofVectorSpace ℝ V
        apply b.ext_elem
        intro i
        simpa using h (b.coord i)
      · intro h F
        rw [h, map_zero]
    rw [h]
    exact ⟨⟨fun ⟨_, hc, hz⟩ ↦ (smul_eq_zero.mp hz).resolve_left hc.ne',
      fun hz ↦ ⟨1, by norm_num, by simp [hz]⟩⟩,
      ⟨fun ⟨_, hc, hz⟩ ↦ (smul_eq_zero.mp hz).resolve_left hc.ne,
      fun hz ↦ ⟨-1, by norm_num, by simp [hz]⟩⟩⟩
  · intro ι _ tail head
    constructor
    · intro h
      by_contra hn
      have hz := congrFun h tail
      norm_num [incidence, hn] at hz
    · rintro rfl
      simp [incidence]
