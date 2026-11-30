import OMAStatements.S_mo_373480

open OMA.S_mo_373480 MvPolynomial

private theorem near_eval {n k : ℕ} {φ ψ : Aut n} (h : Near k φ ψ) :
    ∀ f, φ f - ψ f ∈ idealOfVars (Fin n) (RatFunc ℂ) ^ k := by
  let I := idealOfVars (Fin n) (RatFunc ℂ) ^ k
  intro f
  induction f using MvPolynomial.induction_on with
  | C a =>
    change φ (algebraMap (RatFunc ℂ) (B n) a) - ψ (algebraMap (RatFunc ℂ) (B n) a) ∈ I
    rw [φ.commutes, ψ.commutes, sub_self]
    exact I.zero_mem
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, show φ p * φ (X i) - ψ p * ψ (X i) =
        (φ p - ψ p) * φ (X i) + ψ p * (φ (X i) - ψ (X i)) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (h i))

private theorem integral_limit {n : ℕ} (p : B n)
    (h : ∀ k, ∃ q : B n, IntegralCoeffs q ∧
      q - p ∈ idealOfVars (Fin n) (RatFunc ℂ) ^ k) : IntegralCoeffs p := by
  classical
  rw [IntegralCoeffs, mem_range_map_iff_coeffs_subset]
  intro a ha
  obtain ⟨d, hd, hda⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, hpq⟩ := h (Finsupp.degree d + 1)
  have hdq := (mem_pow_idealOfVars_iff' _ _).mp hpq d (Nat.lt_succ_self _)
  rw [coeff_sub, sub_eq_zero] at hdq
  rw [← hda, ← hdq]
  obtain ⟨f, rfl⟩ := hq
  exact ⟨coeff d f, by rw [coeff_map]⟩

private theorem derivation_near {n : ℕ} (D : Der n) (k : ℕ) (f : B n)
    (hf : f ∈ idealOfVars (Fin n) (RatFunc ℂ) ^ (k + 1)) :
    D f ∈ idealOfVars (Fin n) (RatFunc ℂ) ^ k := by
  let I := idealOfVars (Fin n) (RatFunc ℂ)
  change f ∈ I ^ (k + 1) at hf
  change D f ∈ I ^ k
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro x hx y hy
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      apply (I ^ (k + 1)).add_mem
      · exact (I ^ (k + 1)).mul_mem_right _ hx
      · rw [pow_succ]
        simpa only [mul_comm (D x) y] using
          (show D x * y ∈ I ^ k * I from Ideal.mul_mem_mul (ih x hx) hy)
    · intro x y hx hy
      rw [map_add]
      exact (I ^ (k + 1)).add_mem hx hy

theorem OMA.solution : type_of% @OMA.S_mo_373480.main := by
  intro n
  constructor
  · intro f ψ h
    apply integral_limit
    intro k
    obtain ⟨φ, hn, hc⟩ := h k
    exact ⟨φ f, hc, near_eval hn f⟩
  · intro D ψ h i
    apply integral_limit
    intro k
    obtain ⟨φ, hn, hc⟩ := h (k + 1)
    let I := idealOfVars (Fin n) (RatFunc ℂ)
    have hinv : ψ (φ.symm (X i)) - X i ∈ I ^ (k + 1) := by
      have he := (I ^ (k + 1)).neg_mem (near_eval hn (φ.symm (X i)))
      simpa [neg_sub] using he
    have h1 : φ (D (φ.symm (X i))) - ψ (D (φ.symm (X i))) ∈ I ^ k :=
      Ideal.pow_le_pow_right (Nat.le_succ _) (near_eval hn _)
    let E : Der n :=
      { toLinearMap := ψ.toLinearMap.comp (D.toLinearMap.comp ψ.symm.toLinearMap)
        map_one_eq_zero' := by simp
        leibniz' := by
          intro x y
          simp [D.leibniz, smul_eq_mul] }
    have h2 := derivation_near E k _ hinv
    change (E (ψ (φ.symm (X i)) - X i)) ∈ I ^ k at h2
    rw [map_sub] at h2
    change ψ (D (ψ.symm (ψ (φ.symm (X i))))) - ψ (D (ψ.symm (X i))) ∈ I ^ k at h2
    rw [AlgEquiv.symm_apply_apply] at h2
    exact ⟨φ (D (φ.symm (X i))), hc i, by simpa using (I ^ k).add_mem h1 h2⟩
