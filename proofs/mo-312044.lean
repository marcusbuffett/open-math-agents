import OMAStatements.S_mo_312044

open OMA.S_mo_312044
open scoped BigOperators

open Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_312044.main := by
  intro G _ S _ _ _ ⟨C, r, hC, hr, hg⟩ M hM h
  have h' := h (0 : Additive G →+ ℝ)
  have hconst : (fun n : ℕ =>
      (({g : G | wordLength S g = n ∧
        (0 : Additive G →+ ℝ) (Additive.ofMul g) ∈ Icc (-M) M}).ncard : ℝ) /
      (({g : G | wordLength S g = n}).ncard : ℝ)) = fun _ => (1 : ℝ) := by
    funext n
    have hpositive : (0 : ℝ) < ({g : G | wordLength S g = n}).ncard :=
      (div_pos (pow_pos (by linarith) _) (by linarith)).trans_le (hg n).1
    simp [hM, div_self hpositive.ne']
  rw [hconst] at h'
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')
