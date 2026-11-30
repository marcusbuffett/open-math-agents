import OMAStatements.S_mo_468831

open OMA.S_mo_468831
open scoped BigOperators

open Matrix MvPolynomial Set

private theorem outer_product_iff {K I J : Type*} [Field K] (F : I → J → K) :
    (∃ B : I → K, ∃ D : J → K, ∀ i j, F i j = B i * D j) ↔
    ∀ i i' j j', F i j * F i' j' = F i j' * F i' j := by
  constructor
  · rintro ⟨B, D, h⟩ i i' j j'
    simp_rw [h]
    ring
  · intro h
    by_cases hz : ∃ i j, F i j ≠ 0
    · obtain ⟨i₀, j₀, hz⟩ := hz
      refine ⟨fun i => F i j₀, fun j => F i₀ j / F i₀ j₀, fun i j => ?_⟩
      rw [← mul_div_assoc, eq_div_iff hz]
      exact h i i₀ j j₀
    · push Not at hz
      exact ⟨0, 0, by simp [hz]⟩

private theorem criteria {K : Type*} [Field K] {r s : ℕ}
    (A : Matrix (Position r s) (Position r s) K) :
    (∃ P : (Matrix (Position r s) (Position r s) K)ˣ,
      ∃ B : Matrix (Fin r) (Fin r) K, ∃ D : Matrix (Fin s) (Fin s) K,
        ∀ i j, flatten ((↑P⁻¹ : Matrix _ _ K) * A * (↑P : Matrix _ _ K)) i j = B i.1 i.2 * D j.1 j.2) ↔
    (zeroLocus K (Ideal.span (equations A))).Nonempty := by
  classical
  have unpack (v : Variables r s → K) :
      v ∈ zeroLocus K (Ideal.span (equations A)) ↔
      let P : Matrix (Position r s) (Position r s) K := fun i j => v (.inl (i, j))
      let Q : Matrix (Position r s) (Position r s) K := fun i j => v (.inr (i, j))
      let F := flatten (Q * A * P)
      P * Q = 1 ∧ Q * P = 1 ∧ ∀ i i' j j', F i j * F i' j' = F i j' * F i' j := by
    rw [zeroLocus_span]
    let P : Matrix (Position r s) (Position r s) K := fun i j => v (.inl (i, j))
    let Q : Matrix (Position r s) (Position r s) K := fun i j => v (.inr (i, j))
    let F := flatten (Q * A * P)
    change (∀ f ∈ equations A, aeval v f = 0) ↔
      P * Q = 1 ∧ Q * P = 1 ∧ ∀ i i' j j', F i j * F i' j' = F i j' * F i' j
    let P' : Matrix (Position r s) (Position r s) (MvPolynomial (Variables r s) K) :=
      fun i j => X (.inl (i, j))
    let Q' : Matrix (Position r s) (Position r s) (MvPolynomial (Variables r s) K) :=
      fun i j => X (.inr (i, j))
    let F' := flatten (Q' * A.map C * P')
    let ev : MvPolynomial (Variables r s) K →ₐ[K] K := aeval v
    have hp : P'.map ev = P := Matrix.ext fun i j => aeval_X _ _
    have hq : Q'.map ev = Q := Matrix.ext fun i j => aeval_X _ _
    have ha : (A.map C).map ev = A := by
      apply Matrix.ext
      intro i j
      exact aeval_C v (A i j)
    have eval_P (i j : Position r s) :
        aeval v ((P' * Q' - 1) i j) = (P * Q) i j - (1 : Matrix _ _ K) i j := by
      change ((P' * Q' - 1).map ev) i j = _
      simp only [Matrix.map_sub ev (map_sub ev), Matrix.map_mul (f := ev), hp, hq,
        Matrix.map_one ev (map_zero ev) (map_one ev), Matrix.sub_apply]
    have eval_Q (i j : Position r s) :
        aeval v ((Q' * P' - 1) i j) = (Q * P) i j - (1 : Matrix _ _ K) i j := by
      change ((Q' * P' - 1).map ev) i j = _
      simp only [Matrix.map_sub ev (map_sub ev), Matrix.map_mul (f := ev), hp, hq,
        Matrix.map_one ev (map_zero ev) (map_one ev), Matrix.sub_apply]
    have eval_F (i : Fin r × Fin r) (j : Fin s × Fin s) : aeval v (F' i j) = F i j := by
      change flatten ((Q' * A.map C * P').map ev) i j = _
      rw [Matrix.map_mul (f := ev), Matrix.map_mul (f := ev), hq, ha, hp]
    constructor
    · intro h
      refine ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_, fun i i' j j' => ?_⟩
      · have hz := h _ (Or.inl ⟨i, j, rfl⟩)
        exact sub_eq_zero.mp ((eval_P i j).symm.trans hz)
      · have hz := h _ (Or.inr (Or.inl ⟨i, j, rfl⟩))
        exact sub_eq_zero.mp ((eval_Q i j).symm.trans hz)
      · have hz := h _ (Or.inr (Or.inr ⟨i, i', j, j', rfl⟩))
        change aeval v (F' i j * F' i' j' - F' i j' * F' i' j) = 0 at hz
        simp only [map_sub, map_mul, eval_F, sub_eq_zero] at hz
        exact hz
    · intro ⟨hPQ, hQP, hmin⟩ f hf
      change (∃ i j, f = (P' * Q' - 1) i j) ∨ (∃ i j, f = (Q' * P' - 1) i j) ∨
        ∃ i i' j j', f = F' i j * F' i' j' - F' i j' * F' i' j at hf
      rcases hf with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, i', j, j', rfl⟩
      · rw [eval_P, hPQ, sub_self]
      · rw [eval_Q, hQP, sub_self]
      · simp only [map_sub, map_mul, eval_F, sub_eq_zero]
        exact hmin i i' j j'
  constructor
  · rintro ⟨P, B, D, h⟩
    let v : Variables r s → K := Sum.elim (fun ij => (↑P : Matrix _ _ K) ij.1 ij.2)
      (fun ij => (↑P⁻¹ : Matrix _ _ K) ij.1 ij.2)
    refine ⟨v, (unpack v).mpr ⟨P.val_inv, P.inv_val, ?_⟩⟩
    exact (outer_product_iff _).mp ⟨fun ij => B ij.1 ij.2, fun ij => D ij.1 ij.2, h⟩
  · rintro ⟨v, hv⟩
    obtain ⟨hPQ, hQP, h⟩ := (unpack v).mp hv
    let P : Matrix (Position r s) (Position r s) K := fun i j => v (.inl (i, j))
    let Q : Matrix (Position r s) (Position r s) K := fun i j => v (.inr (i, j))
    let U : (Matrix (Position r s) (Position r s) K)ˣ := ⟨P, Q, hPQ, hQP⟩
    obtain ⟨B, D, hBD⟩ := (outer_product_iff _).mpr h
    exact ⟨U, fun i j => B (i, j), fun i j => D (i, j), hBD⟩

theorem OMA.solution : type_of% @OMA.S_mo_468831.main := by
  intro K _ n A r s e _ _
  dsimp
  constructor
  · exact criteria _
  intro _
  refine (criteria _).trans ?_
  let I := Ideal.span (equations (Matrix.reindex e e A))
  change (zeroLocus K I).Nonempty ↔ I ≠ ⊤
  constructor
  · intro h htop
    rw [htop, zeroLocus_top] at h
    simp at h
  · intro hI
    by_contra h
    have he : zeroLocus K I = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hrad := vanishingIdeal_zeroLocus_eq_radical (K := K) I
    rw [he, vanishingIdeal_empty] at hrad
    have h1 : (1 : MvPolynomial (Variables r s) K) ∈ I.radical := hrad ▸ Submodule.mem_top
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp h1
    exact hI (Ideal.eq_top_of_isUnit_mem _ (by simpa using hk) isUnit_one)
