import OMAStatements.S_mo_507480

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_507480.main := by
  intro C₁ C₂ A₁ A₂ _ _ _ _ _ _ _ _ i₁ i₂ _ _ _ _ _ _ F _ _ hlim hcol S hS
  let T := S.map F.inverse
  have hSker : IsLimit (KernelFork.ofι S.f S.zero) := by
    apply isLimitOfReflects i₂
    exact (isLimitMapConeForkEquiv' i₂ S.zero).symm hS.fIsKernel
  have hScoker : IsColimit (CokernelCofork.ofπ S.g S.zero) := by
    apply isColimitOfReflects i₂
    exact (isColimitMapCoconeCoforkEquiv' i₂ S.zero).symm hS.gIsCokernel
  have hTker : IsLimit (KernelFork.ofι T.f T.zero) :=
    isLimitForkMapOfIsLimit' F.inverse S.zero hSker
  have hTcoker : IsColimit (CokernelCofork.ofπ T.g T.zero) :=
    isColimitCoforkMapOfIsColimit' F.inverse S.zero hScoker
  let _ := hlim T.g
  let _ := hcol T.f
  have hk : IsLimit (KernelFork.ofι (T.map i₁).f (T.map i₁).zero) :=
    isLimitForkMapOfIsLimit' i₁ T.zero hTker
  have hc : IsColimit (CokernelCofork.ofπ (T.map i₁).g (T.map i₁).zero) :=
    isColimitCoforkMapOfIsColimit' i₁ T.zero hTcoker
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hk)
    (mono_of_isLimit_fork hk) (epi_of_isColimit_cofork hc)
