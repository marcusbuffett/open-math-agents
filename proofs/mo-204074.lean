import OMAStatements.S_mo_204074

open OMA.S_mo_204074
open scoped BigOperators

open scoped InnerProductSpace

private theorem gram_isometry {n d : ℕ} {v w : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : Matrix.gram ℝ v = Matrix.gram ℝ w) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), ∀ i, U (v i) = w i := by
  let a := Fintype.linearCombination ℝ v
  let b := Fintype.linearCombination ℝ w
  have hg (i j : Fin n) : ⟪v i, v j⟫_ℝ = ⟪w i, w j⟫_ℝ :=
    congrFun (congrFun h i) j
  have hn (x : Fin n → ℝ) : ‖a x‖ = ‖b x‖ := by
    have hs : ⟪a x, a x⟫_ℝ = ⟪b x, b x⟫_ℝ := by
      simp only [a, b, Fintype.linearCombination_apply, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right, hg]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hs
    nlinarith [norm_nonneg (a x), norm_nonneg (b x)]
  have hk : LinearMap.ker a ≤ LinearMap.ker b := by
    intro x hx
    simp only [LinearMap.mem_ker] at hx ⊢
    simpa [hx] using (hn x).symm
  let q := (LinearMap.ker a).liftQ b hk
  let T := q.comp a.quotKerEquivRange.symm.toLinearMap
  have ht (x : Fin n → ℝ) : T (a.rangeRestrict x) = b x := by
    change q (a.quotKerEquivRange.symm ⟨a x, _⟩) = b x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let I : LinearMap.range a →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometry.mk T (by
      rintro ⟨_, x, rfl⟩
      change ‖T (a.rangeRestrict x)‖ = ‖a x‖
      rw [ht]
      exact (hn x).symm)
  let U := I.extend
  have hsurj : Function.Surjective U :=
    (LinearMap.injective_iff_surjective (f := U.toLinearMap)).mp U.injective
  refine ⟨LinearIsometryEquiv.ofSurjective U hsurj, fun i ↦ ?_⟩
  let x : Fin n → ℝ := Pi.single i (1 : ℝ)
  have ha : a x = v i := by simp [a, x, Fintype.linearCombination_apply_single]
  have hb : b x = w i := by simp [b, x, Fintype.linearCombination_apply_single]
  change U (v i) = w i
  rw [← ha, ← hb]
  exact (I.extend_apply (a.rangeRestrict x)).trans (ht x)

theorem OMA.solution : type_of% @OMA.S_mo_204074.main := by
  intro n d
  let E := EuclideanSpace ℝ (Fin d)
  let orbit (x : Fin n → E) :=
    Set.range (fun p : Equiv.Perm (Fin n) ↦ Matrix.gram ℝ (x ∘ p))
  let choose (s : Set (Matrix (Fin n) (Fin n) ℝ)) (h : s.Nonempty) : Matrix (Fin n) (Fin n) ℝ :=
    h.choose
  have hne (x : Fin n → E) : (orbit x).Nonempty :=
    ⟨_, Equiv.refl _, rfl⟩
  let normal (x : Fin n → E) := choose (orbit x) (hne x)
  have hmem (x : Fin n → E) : normal x ∈ orbit x := (hne x).choose_spec
  refine ⟨normal, ?_, ?_⟩
  · intro x
    obtain ⟨p, hp⟩ := hmem x
    exact ⟨p, hp.symm⟩
  · intro x y
    constructor
    · intro h
      obtain ⟨p, hp⟩ := hmem x
      obtain ⟨q, hq⟩ := hmem y
      obtain ⟨U, hU⟩ := gram_isometry (hp.trans (h.trans hq.symm))
      refine ⟨q.symm.trans p, U, fun i ↦ ?_⟩
      simpa using hU (q.symm i)
    · rintro ⟨p, U, hU⟩
      have hperm (q : Equiv.Perm (Fin n)) :
          Matrix.gram ℝ (x ∘ (q.trans p)) = Matrix.gram ℝ (y ∘ q) := by
        ext i j
        change ⟪x (p (q i)), x (p (q j))⟫_ℝ = ⟪y (q i), y (q j)⟫_ℝ
        rw [← hU (q i), ← hU (q j), U.inner_map_map]
      have horbit : orbit x = orbit y := by
        ext z
        simp only [orbit, Set.mem_range]
        constructor
        · rintro ⟨q, rfl⟩
          refine ⟨q.trans p.symm, ?_⟩
          have hc : x ∘ ((q.trans p.symm).trans p) = x ∘ q := by
            funext i
            exact congrArg x (p.apply_symm_apply (q i))
          simpa only [hc] using (hperm (q.trans p.symm)).symm
        · rintro ⟨q, rfl⟩
          exact ⟨q.trans p, hperm q⟩
      exact congrArg (fun s : {s : Set (Matrix (Fin n) (Fin n) ℝ) // s.Nonempty} ↦
        choose s.1 s.2) (Subtype.ext (a1 := ⟨orbit x, hne x⟩) (a2 := ⟨orbit y, hne y⟩) horbit)
