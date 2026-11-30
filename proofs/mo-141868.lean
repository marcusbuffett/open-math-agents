import OMAStatements.S_mo_141868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_141868.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ K push v dv hv hc
    dsimp only
    simp only [Equiv.symm_apply_apply]
    exact ⟨hv, by convert hc using 1; ext t; exact (hv t).deriv⟩
  · intro X E _ _ D V u v du dv h hv hu hd hc
    have ht (t : ℝ) (x : X) : du t x (1, 0) + du t x (0, V t x) = dv t x := by
      have htraj := (hasDerivAt_id t).prodMk (hv t x)
      have hchain := (hu t x).comp_hasDerivAt t htraj
      change HasDerivAt (fun s => u (s, D s x)) (du t x (1, V t x)) t at hchain
      simp only [h] at hchain
      have he := hchain.unique (hd t x)
      rw [← map_add, show ((1, 0) : ℝ × E) + (0, V t x) = (1, V t x) by simp]
      exact he
    exact ⟨ht, fun x => by simpa only [ht] using hc x⟩
  · intro d w h0 hd hw
    dsimp
    refine ⟨fun _ => by simp [h0], fun _ _ => by ring, ?_, ?_, ?_, ?_, ?_⟩
    · intro t x
      exact (hd t).const_add x
    · intro t x
      exact (hd t).const_sub x
    · intro t x
      exact (hasDerivAt_id x).sub_const _
    · exact fun h => hw (by simpa only [Pi.neg_def, neg_neg] using h.neg)
    · simpa only [neg_add_cancel] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
