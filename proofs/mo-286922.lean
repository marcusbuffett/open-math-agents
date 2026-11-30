import OMAStatements.S_mo_286922


open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_286922.main := by
  classical
  intro n
  let c : Fin 3 → ℂ := fun i => (i.val : ℂ) + 1
  have hc (i : Fin 3) : c i ≠ 0 := by
    have hi : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    intro h
    have h' := congrArg Complex.re h
    simp [c] at h'
    linarith
  let F : Fin 3 → Finset (MvPolynomial (Fin n) ℂ) :=
    fun i => Finset.univ.image fun j => C (c i) * X j
  refine ⟨F, ?_, ?_, ?_, ⟨X, algebraicIndependent_X _ _, ?_⟩⟩
  · intro i P hP
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hP
    constructor
    · have hu : IsUnit (C (c i) : MvPolynomial (Fin n) ℂ) :=
        (isUnit_iff_ne_zero.mpr (hc i)).map C
      exact (irreducible_isUnit_mul hu).mpr (X_prime (i := j)).irreducible
    · calc
        _ ≤ (C (c i) : MvPolynomial (Fin n) ℂ).totalDegree +
            (X j : MvPolynomial (Fin n) ℂ).totalDegree := totalDegree_mul _ _
        _ ≤ 2 := by simp
  · intro P hP
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hP.1
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hP.2.1
    have he := congrArg (eval fun _ : Fin n => (1 : ℂ)) (hj.trans hk.symm)
    norm_num [c] at he
  · intro i j k _ _ _ P hP Q hQ
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hP
    refine ⟨C (c k) * X a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, ?_⟩
    intro x hx _
    have hxa : x a = 0 := by simpa [hc i] using hx
    simp [hxa]
  · intro i
    exact ⟨0, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [c]⟩⟩
