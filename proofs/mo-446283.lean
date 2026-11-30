import OMAStatements.S_mo_446283

open OMA.S_mo_446283
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_446283.main := by
  have count (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      subtractions a b + 1 = quotientSum a b := by
    induction a, b using subtractions.induct with
    | case1 a => omega
    | case2 a hb' =>
      rw [subtractions, if_neg hb', if_pos rfl, quotientSum, dif_neg hb',
        Nat.div_self hb, Nat.mod_self, quotientSum, dif_pos rfl, add_zero]
    | case3 a b hb' hne hlt ih =>
      rw [subtractions, if_neg hb', if_neg hne, if_pos hlt,
        quotientSum, dif_neg hb', Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_add]
      exact ih hb ha
    | case4 a b hb' hne hlt ih =>
      have hs : a - b + b = a := Nat.sub_add_cancel (by omega)
      have hdiv : a / b = (a - b) / b + 1 := by
        conv_lhs => rw [← hs]
        exact Nat.add_div_right _ hb
      have hmod : a % b = (a - b) % b := by
        conv_lhs => rw [← hs]
        exact Nat.add_mod_right _ _
      have hquot : quotientSum a b = quotientSum (a - b) b + 1 := by
        rw [quotientSum, dif_neg hb', hdiv, hmod]
        conv_rhs => lhs; rw [quotientSum, dif_neg hb']
        omega
      rw [subtractions, if_neg hb', if_neg hne, if_neg hlt, hquot, ← ih (by omega) hb]
      omega
  have bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
      a + b ≤ 2 ^ (subtractions a b + 1) := by
    induction a, b using subtractions.induct with
    | case1 a => omega
    | case2 a hb' =>
      rw [Nat.coprime_self] at hc
      subst a
      rw [subtractions]
      decide
    | case3 a b hb' hne hlt ih =>
      rw [subtractions, if_neg hb', if_neg hne, if_pos hlt, add_comm a b]
      exact ih hb ha hc.symm
    | case4 a b hb' hne hlt ih =>
      have hc' := (Nat.coprime_sub_self_left (by omega : b ≤ a)).mpr hc
      have h := ih (by omega) hb hc'
      rw [subtractions, if_neg hb', if_neg hne, if_neg hlt,
        show 1 + subtractions (a - b) b + 1 = (subtractions (a - b) b + 1) + 1 by omega,
        pow_succ]
      omega
  intro n hn
  dsimp only
  let pairs := (Finset.Ico 1 n).filter (fun a => a.Coprime (n - a))
  have ha (a : ℕ) (h : a ∈ pairs) : 0 < a ∧ a < n ∧ a.Coprime (n - a) := by
    have h' := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_Ico.mp h'.1).1, (Finset.mem_Ico.mp h'.1).2, h'.2⟩
  have hne : 0 < pairs.card := Finset.card_pos.mpr ⟨1, by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, Nat.coprime_one_left _⟩⟩
  have hcard : 0 < (pairs.card : ℝ) := by exact_mod_cast hne
  change (∑ a ∈ pairs, (subtractions a (n - a) : ℝ)) / (pairs.card : ℝ) + 1 =
    (∑ a ∈ pairs, (quotientSum a (n - a) : ℝ)) / (pairs.card : ℝ) ∧ _
  constructor
  · have hsum : (∑ a ∈ pairs, (quotientSum a (n - a) : ℝ)) =
        (∑ a ∈ pairs, (subtractions a (n - a) : ℝ)) + (pairs.card : ℝ) := by
      rw [← show (∑ _a ∈ pairs, (1 : ℝ)) = (pairs.card : ℝ) by simp, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a h
      exact_mod_cast (count a (n - a) (ha a h).1 (by have := (ha a h).2.1; omega)).symm
    rw [hsum, add_div, div_self hcard.ne']
  · intro k hk
    apply (le_div_iff₀ hcard).mpr
    have hlo (a : ℕ) (h : a ∈ pairs) : (k : ℝ) ≤ subtractions a (n - a) := by
      obtain ⟨h₁, h₂, h₃⟩ := ha a h
      have h' := bound a (n - a) h₁ (by omega) h₃
      rw [show a + (n - a) = n by omega] at h'
      have hpow : 2 ^ k < 2 ^ (subtractions a (n - a) + 1) := hk.trans_le h'
      exact_mod_cast (show k ≤ subtractions a (n - a) by
        have hlt := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).lt_iff_lt.mp hpow
        omega)
    simpa [mul_comm] using Finset.sum_le_sum (s := pairs) hlo
