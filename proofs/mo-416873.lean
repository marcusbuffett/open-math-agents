import OMAStatements.S_mo_416873

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_416873.main := by
  intro K L _ _ _ _ p hp _ x hx
  dsimp only
  obtain ⟨n, hn⟩ := IsPurelyInseparable.minpoly_eq_X_sub_C_pow K p x
  have hnpos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    have hd := congrArg natDegree hn
    simp [hn0] at hd
    exact hx (minpoly.natDegree_eq_one_iff.mp hd)
  have hdeg : 2 ≤ p ^ n := by
    calc
      2 ≤ p := hp.out.two_le
      _ ≤ p ^ n := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
        rw [pow_succ]
        have := pow_pos hp.out.pos k
        nlinarith
  refine ⟨⟨n, hnpos, hn⟩, ?_⟩
  rw [hn]
  let f : L[X] := (X - C x) ^ (p ^ n)
  have hpoint (φ : AdjoinRoot f →ₐ[L] L) : φ (AdjoinRoot.root f) = x := by
    have he :
        f.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) =
          (AdjoinRoot.root f - AdjoinRoot.of f x) ^ (p ^ n) := by
      change eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) ((X - C x) ^ (p ^ n)) = _
      rw [eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
    have hroot := congrArg φ (he.symm.trans (AdjoinRoot.eval₂_root f))
    have hxmap : φ (AdjoinRoot.of f x) = x := φ.commutes x
    rw [map_pow, map_sub, hxmap, map_zero] at hroot
    by_contra hx'
    exact (pow_ne_zero _ (sub_ne_zero.mpr hx')) hroot
  refine ⟨?_, hpoint, ?_⟩
  · have hxroot : f.eval₂ (AlgHom.id L L) x = 0 := by
      change eval₂ (AlgHom.id L L) x ((X - C x) ^ (p ^ n)) = 0
      rw [eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
      change (x - x) ^ (p ^ n) = 0
      rw [sub_self, zero_pow (show p ^ n ≠ 0 by omega)]
    let φ := AdjoinRoot.liftAlgHom f (AlgHom.id L L) x hxroot
    refine ⟨φ, hpoint φ, fun ψ hψ => AdjoinRoot.algHom_ext ?_⟩
    exact hψ.trans (hpoint φ).symm
  · intro c
    let a : TrivSqZeroExt L L := (TrivSqZeroExt.inl x : TrivSqZeroExt L L) + TrivSqZeroExt.inr c
    have ha : f.eval₂ (Algebra.ofId L (TrivSqZeroExt L L)) a = 0 := by
      simp only [f, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
      change (a - algebraMap L (TrivSqZeroExt L L) x) ^ (p ^ n) = 0
      have hsub : a - algebraMap L (TrivSqZeroExt L L) x = TrivSqZeroExt.inr c := by
        change (TrivSqZeroExt.inl x : TrivSqZeroExt L L) + TrivSqZeroExt.inr c - TrivSqZeroExt.inl x = _
        abel
      rw [hsub, ← Nat.sub_add_cancel hdeg, pow_add, pow_two,
        TrivSqZeroExt.inr_mul_inr, mul_zero]
    let φ := AdjoinRoot.liftAlgHom f (Algebra.ofId L (TrivSqZeroExt L L)) a ha
    have hφ : φ (AdjoinRoot.root f) = a := AdjoinRoot.liftAlgHom_root _ _ _ _
    exact ⟨φ, hφ, fun ψ hψ => AdjoinRoot.algHom_ext (hψ.trans hφ.symm)⟩
