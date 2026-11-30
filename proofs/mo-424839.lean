import OMAStatements.S_mo_424839

open OMA.S_mo_424839
open scoped BigOperators

private theorem invariant_frobenius
    {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (p : ℕ) [hprime : Fact p.Prime] [CharP K p] [PerfectRing K p]
    (v : Valuation K Γ) :
    (∀ x, v (frobeniusEquiv K p x) = v x) ↔ ∀ x ≠ 0, v x = 1 := by
  constructor
  · intro h x hx
    have hp : (v x) ^ p = v x := by
      have hh : v (x ^ p) = v x := h x
      simpa using hh
    have hinj := pow_right_injective₀ (a := v x) (pos_iff_ne_zero.mpr (by simpa using hx))
    by_contra hn
    have bad : p = 1 := hinj hn (by simpa using hp)
    exact hprime.out.ne_one bad
  · intro h x
    by_cases hx : x = 0
    · simp [hx]
    · rw [h x hx, h _ ((map_ne_zero (frobeniusEquiv K p)).2 hx)]

theorem OMA.solution : type_of% @OMA.S_mo_424839.main := by
  constructor
  · intro K Γ _ _ p _ _ _ v
    exact invariant_frobenius p v
  · intro h
    let K := AlgebraicClosure (RatFunc (ZMod 2))
    obtain ⟨Γ, _, v, ⟨x, hx, hv⟩, hinv⟩ := h K (frobeniusEquiv K 2)
    exact hv ((invariant_frobenius 2 v).mp hinv x hx)
