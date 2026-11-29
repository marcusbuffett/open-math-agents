import OMAStatements.S_arxiv_2609_36629

open OMA.S_arxiv_2609_36629

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_36629.main := by
  intro a b c d hg
  dsimp
  have hv : (fun j => (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) GaussianInt) *ᵥ standardCusps j) =
      ![![a,c], ![b,d], ![a,c] + ![b,d], imagUnit • ![a,c] + ![b,d],
        (1 + imagUnit) • ![a,c] + ![b,d], ![a,c] + (1 - imagUnit) • ![b,d]] := by
    funext j i
    fin_cases j <;> fin_cases i <;>
      simp [standardCusps, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  refine ⟨hv, ?_, ?_⟩
  · funext j
    rw [show (!![a, b; c, d] *ᵥ standardCusps j) =
        _ from congrFun hv j]
    fin_cases j <;> simp
  · intro a' b' hg'
    rw [Matrix.det_fin_two_of] at hg hg'
    let t := a * (b' - b) - b * (a' - a)
    have hcross : (a' - a) * d = (b' - b) * c := by linear_combination hg' - hg
    have htc : t * c = a' - a := by
      dsimp [t]
      linear_combination (a' - a) * hg - a * hcross
    have htd : t * d = b' - b := by
      dsimp [t]
      linear_combination (b' - b) * hg - b * hcross
    have hleft (s : GaussianInt) :
        (!![1, s; 0, 1] : Matrix (Fin 2) (Fin 2) GaussianInt) * !![a, b; c, d] =
          !![a + s * c, b + s * d; c, d] := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    refine ⟨t, ?_, ?_⟩
    · change !![a', b'; c, d] = _ * _
      rw [hleft, htc, htd, add_sub_cancel, add_sub_cancel]
    · intro s hs
      change !![a', b'; c, d] = _ at hs
      rw [hleft] at hs
      have hsc := congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianInt => M 0 0) hs
      have hsd := congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianInt => M 0 1) hs
      simp at hsc hsd
      calc
        s = a * (s * d) - b * (s * c) := by linear_combination -s * hg
        _ = t := by dsimp [t]; rw [show s * d = b' - b by linear_combination -hsd,
          show s * c = a' - a by linear_combination -hsc]
