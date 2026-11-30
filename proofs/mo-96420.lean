import OMAStatements.S_mo_96420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_96420.main := by
  refine ⟨ENNReal, inferInstance, inferInstance, rfl, zero_ne_one, ?_, ?_,
    fun _ _ => ⟨ENNReal.add_sInf, ENNReal.mul_sSup⟩⟩
  · intro S hS
    have hn : S.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, sInf_empty] at hS
      exact top_ne_bot hS
    obtain ⟨b, hb⟩ := hn
    exact ⟨b, hb, le_top⟩
  · intro a b ha hb
    rcases le_total a b with hab | hba
    · rwa [inf_eq_left.mpr hab]
    · rwa [inf_eq_right.mpr hba]
