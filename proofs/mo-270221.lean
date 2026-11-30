import OMAStatements.S_mo_270221
import Mathlib

open OMA.S_mo_270221 Polynomial

private lemma eval_clear (u v : ℂ[X]) (e : ℤ) (z : ℂ) (hz : z ≠ 0) :
    (clear u v e).eval z = 0 ↔ u.eval z = v.eval z * z ^ e := by
  have hpow : z ^ e * z ^ (-e).toNat = z ^ e.toNat := by
    rw [← zpow_natCast z (-e).toNat, ← zpow_add₀ hz, ← zpow_natCast z e.toNat]
    congr 1
    omega
  simp only [clear, eval_sub, eval_mul, eval_pow, eval_X, sub_eq_zero]
  rw [← hpow, ← mul_assoc, mul_left_inj' (pow_ne_zero _ hz)]

private lemma admissible_root (G R : ℂ[X]) (hR : R ≠ 0) :
    (∃ z, G.eval z = 0 ∧ R.eval z ≠ 0) ↔ ¬ G ∣ R ^ G.natDegree := by
  classical
  constructor
  · rintro ⟨z, hg, hr⟩ h
    obtain ⟨H, hH⟩ := h
    have := congrArg (eval z) hH
    simp [hg, pow_ne_zero _ hr] at this
  · intro h
    by_cases hG : G = 0
    · have hnot : ¬ ∀ z, R.eval z = 0 := by
        intro he
        exact hR (Polynomial.funext fun z => by simpa using he z)
      obtain ⟨z, hz⟩ := not_forall.mp hnot
      exact ⟨z, by simp [hG], hz⟩
    · by_contra! hroot
      apply h
      rw [(IsAlgClosed.splits G).dvd_iff_roots_le_roots hG (pow_ne_zero _ hR),
        roots_pow, Multiset.le_iff_count]
      intro z
      by_cases hg : z ∈ G.roots
      · have hr : z ∈ R.roots := (mem_roots hR).mpr (hroot z ((mem_roots hG).mp hg))
        have hc : 1 ≤ R.roots.count z := by
          exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hr)
        calc
          G.roots.count z ≤ G.roots.card := Multiset.count_le_card _ _
          _ ≤ G.natDegree := card_roots' _
          _ ≤ (G.natDegree • R.roots).count z := by
            rw [Multiset.count_nsmul]
            simpa using Nat.mul_le_mul_left G.natDegree hc
      · simp [Multiset.count_eq_zero_of_notMem hg]

theorem OMA.solution : type_of% @OMA.S_mo_270221.main := by
  intro C₁₁ C₁₂ C₂₂ x y _
  dsimp only
  let e : ℤ := 1 - (C₁₁ : ℤ) + C₁₂
  let f : ℤ := (C₁₁ : ℤ) - 1 - 2 * C₁₂ + C₂₂
  let A : ℂ := (-1) ^ C₁₁ * x ^ C₁₁
  let B : ℂ := (-1 : ℂ) ^ ((C₂₂ : ℤ) - C₁₁) * x ^ ((C₁₂ : ℤ) - C₁₁)
  let P := clear (C y * (X - C x)) (C A) e
  let Q := clear (X - 1) (C B * (C x - X)) f
  let G := EuclideanDomain.gcd P Q
  let R : ℂ[X] := X * (X - C x) * (X - 1)
  have hR : R ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero x))
    simpa using X_sub_C_ne_zero (1 : ℂ)
  change (∃ z : ℂ, z ≠ 0 ∧ z ≠ x ∧ z ≠ 1 ∧
    y = A * z ^ e / (z - x) ∧ 1 = B * (x - z) * z ^ f / (z - 1)) ↔ ¬ G ∣ R ^ G.natDegree
  rw [← admissible_root G R hR]
  apply exists_congr
  intro z
  have hr : R.eval z ≠ 0 ↔ z ≠ 0 ∧ z ≠ x ∧ z ≠ 1 := by
    simp [R, sub_ne_zero, and_assoc]
  have hg : G.eval z = 0 ↔ P.eval z = 0 ∧ Q.eval z = 0 := by
    simp only [← IsRoot.def, ← dvd_iff_isRoot, G]
    exact ⟨fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _),
      h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩, fun h => EuclideanDomain.dvd_gcd h.1 h.2⟩
  rw [hr, hg]
  by_cases hz : z = 0
  · simp [hz]
  by_cases hx : z = x
  · simp [hx]
  by_cases h1 : z = 1
  · simp [h1]
  have hp := eval_clear (C y * (X - C x)) (C A) e z hz
  have hq := eval_clear (X - 1) (C B * (C x - X)) f z hz
  rw [show P.eval z = 0 ↔ y = A * z ^ e / (z - x) by
        rw [eq_div_iff (sub_ne_zero.mpr hx)]
        simpa [P] using hp,
      show Q.eval z = 0 ↔ 1 = B * (x - z) * z ^ f / (z - 1) by
        rw [eq_div_iff (sub_ne_zero.mpr h1)]
        simpa [Q] using hq]
  simp [hz, hx, h1]
