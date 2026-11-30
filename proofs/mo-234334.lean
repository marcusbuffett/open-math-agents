import OMAStatements.S_mo_234334

open Polynomial

private theorem pseudoDivision {R : Type} [CommRing R] [IsDomain R]
    (f g : R[X]) (hg : g ≠ 0) :
    ∃ (k : ℕ) (q r : R[X]), C g.leadingCoeff ^ k * f = g * q + r ∧ r.degree < g.degree := by
  have hl : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
  induction hf : f.degree using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : WithBot ℕ → WithBot ℕ → Prop)) generalizing f with
  | h d ih =>
    by_cases hsmall : f.degree < g.degree
    · exact ⟨0, 0, f, by simp, hsmall⟩
    have hf₀ : f ≠ 0 := by
      intro h
      apply hsmall
      rw [h, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hg)
    have hd : g.natDegree ≤ f.natDegree := by
      simpa [degree_eq_natDegree hg, degree_eq_natDegree hf₀] using le_of_not_gt hsmall
    let a := C g.leadingCoeff * f
    let b := g * (C f.leadingCoeff * X ^ (f.natDegree - g.natDegree))
    have ha : a.degree = f.degree := degree_C_mul hl
    have hb : b.degree = f.degree := by
      simp only [b, degree_mul, degree_C_mul_X_pow _ (leadingCoeff_ne_zero.mpr hf₀),
        degree_eq_natDegree hg, degree_eq_natDegree hf₀]
      norm_cast
      omega
    have hc : a.leadingCoeff = b.leadingCoeff := by
      change (C g.leadingCoeff * f).leadingCoeff = (g * (C f.leadingCoeff * X ^ _)).leadingCoeff
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_C_mul_X_pow]
    have hlt : (a - b).degree < f.degree := by
      rw [← ha]
      exact degree_sub_lt_left (ha.trans hb.symm)
        (mul_ne_zero (by simpa) hf₀) hc
    obtain ⟨k, q, r, heq, hr⟩ := ih _ (hf ▸ hlt) (a - b) rfl
    refine ⟨k + 1, q + C g.leadingCoeff ^ k *
        (C f.leadingCoeff * X ^ (f.natDegree - g.natDegree)), r, ?_, hr⟩
    rw [pow_succ, mul_assoc]
    change C g.leadingCoeff ^ k * a = _
    rw [← sub_add_cancel a b, mul_add, heq]
    dsimp [b]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_234334.main := by
  intro f g hg
  let G := g.map (C : ℤ →+* Polynomial ℤ)
  have hG : G ≠ 0 := by
    intro h
    apply hg
    exact Polynomial.map_injective C C_injective (by simpa [G] using h)
  obtain ⟨k, q, r, he, hd⟩ := pseudoDivision f G hG
  have hl : G.leadingCoeff = C g.leadingCoeff := leadingCoeff_map_of_injective C_injective g
  refine ⟨k, C G.leadingCoeff ^ k * q, C G.leadingCoeff ^ k * r, ?_, ?_, ?_⟩
  · change C (C (g.leadingCoeff ^ (2 * k))) * f = G * _ + _
    rw [map_pow, ← hl, map_pow, two_mul, pow_add, mul_assoc, he]
    ring
  · rw [← degree_map_eq_of_injective C_injective (p := g)]
    by_cases hr : r = 0
    · simpa [hr] using bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hG)
    · rw [← map_pow, degree_C_mul (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hG))]
      exact hd
  · intro a b hgzero
    let ev := eval₂RingHom (eval₂RingHom (Int.castRingHom ℝ) b) a
    have hEval : ev G = 0 := by
      change eval₂ _ _ (g.map _) = 0
      rw [eval₂_map]
      have hComp : (eval₂RingHom (Int.castRingHom ℝ) b).comp C = Int.castRingHom ℝ := by
        ext z
        simp
      rwa [hComp]
    have h := congrArg ev he
    change ev (C G.leadingCoeff ^ k * f) = ev (G * q + r) at h
    simp only [map_mul, map_pow, map_add, hEval, zero_mul, zero_add] at h
    have hLead : ev (C G.leadingCoeff) = (g.leadingCoeff : ℝ) := by
      rw [hl]
      simp [ev]
    change ev (C G.leadingCoeff ^ k * r) = _ * ev f
    rw [map_mul, map_pow, ← h, hLead, two_mul, pow_add, mul_assoc]
