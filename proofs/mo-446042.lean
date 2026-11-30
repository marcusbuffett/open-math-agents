import OMAStatements.S_mo_446042

open OMA.S_mo_446042
open scoped BigOperators

open Set Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_446042.main := by
  classical
  intro G _ _ α _
  constructor
  · have hn : Fintype.card G ≠ 0 := Fintype.card_ne_zero
    have hfinite (g : G) :
        ({z : ℂˣ | z ^ Fintype.card G = ∏ h, α g h} : Set ℂˣ).Finite := by
      let P : ℂ[X] := X ^ Fintype.card G - C (((∏ h, α g h) : ℂˣ) : ℂ)
      have hP : P ≠ 0 := by
        intro h
        have hc := congrArg (fun p : ℂ[X] => p.coeff (Fintype.card G)) h
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C,
          if_neg hn, sub_zero, Polynomial.coeff_zero] at hc
        exact one_ne_zero hc
      refine Set.Finite.of_injOn (f := fun z : ℂˣ => (z : ℂ)) ?_
        Units.val_injective.injOn (Polynomial.finite_setOfPred_isRoot hP)
      intro z hz
      have hc := congrArg (fun u : ℂˣ => (u : ℂ)) hz
      change P.IsRoot (z : ℂ)
      simp only [P, Polynomial.IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
      exact hc
    apply (Set.Finite.pi (fun g => hfinite g)).subset
    intro b hb
    exact fun g _ => hb g
  · constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_, hb⟩
      intro g
      have hperm : (∏ h, b (g * h)) = ∏ h, b h := Equiv.prod_comp (Equiv.mulLeft g) b
      simp only [hb, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, hperm, mul_div_cancel_right]
    · rintro ⟨b, _, hb⟩
      exact ⟨b, hb⟩
