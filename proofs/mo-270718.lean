import OMAStatements.S_mo_270718

open OMA.S_mo_270718 SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_270718.main := by
  intro G H _ _ φ P Q _ _ _ _ hP hQ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply Prod.ext
    · funext t
      simp [act]
    · simp [act]
  · intro k l x
    apply Prod.ext
    · funext t
      simp only [act, mul_left, mul_right, map_mul, mul_smul, mul_inv_rev, mul_assoc,
        inv_inv, MulAut.mul_apply]
    · simp [act, mul_right, mul_smul]
  · intro k x y hxy
    exact ⟨fun t => hP _ (hxy.1 _), hQ _ hxy.2⟩
  · intro P' Q' _ _ _ _ f g hf hg k x
    exact Prod.ext (funext fun t => hf _ _) (hg _ _)
  · intro R _ _ hR f g hf hg
    let F : R →o (H → P) × Q :=
      ⟨fun r => (fun t => f ((inr t⁻¹ : G ⋊[φ] H) • r), g r),
        fun _ _ h => ⟨fun t => f.monotone (hR (inr t⁻¹) h), g.monotone h⟩⟩
    refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro k r
      apply Prod.ext
      · funext t
        change f ((inr t⁻¹ : G ⋊[φ] H) • (k • r)) =
          φ t⁻¹ k.left • f ((inr (k.right⁻¹ * t)⁻¹ : G ⋊[φ] H) • r)
        have hk : (inr t⁻¹ : G ⋊[φ] H) * k =
            inl (φ t⁻¹ k.left) * inr (k.right⁻¹ * t)⁻¹ := by
          ext <;> simp [mul_left, mul_right, mul_inv_rev]
        rw [← mul_smul, hk, mul_smul, hf]
      · exact hg k r
    · intro r
      exact ⟨by change f ((inr (1 : H)⁻¹ : G ⋊[φ] H) • r) = f r; simp, rfl⟩
    · constructor
      · rintro ⟨e, he⟩
        exact ⟨fun p => ⟨e.symm p, by rw [← he, e.apply_symm_apply]⟩,
          fun r r' h => e.le_iff_le.mp (by simpa only [he] using h)⟩
      · rintro ⟨hSurj, hReflect⟩
        have hInj : Function.Injective F := by
          intro r r' h
          exact le_antisymm (hReflect _ _ h.le) (hReflect _ _ h.ge)
        let e : R ≃ (H → P) × Q := Equiv.ofBijective F ⟨hInj, hSurj⟩
        exact ⟨⟨e, fun {r r'} => ⟨hReflect r r', fun h => F.monotone h⟩⟩, fun _ => rfl⟩
    · intro F' hF'
      apply OrderHom.ext
      funext r
      apply Prod.ext
      · funext t
        have ht := congrArg (fun p : (H → P) × Q => p.1 1)
          (hF'.1 (inr t⁻¹) r)
        rw [(hF'.2.1 ((inr t⁻¹ : G ⋊[φ] H) • r)).1] at ht
        simpa [F, act] using ht.symm
      · exact (hF'.2.1 r).2
