import OMAStatements.S_mo_297061

open OMA.S_mo_297061 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_297061.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    constructor
    · intro hf
      exact Primrec.beq.to_comp.comp (hf.comp Computable.fst) Computable.snd
    · intro hg
      let search : ℕ → ℕ → Option ℕ :=
        fun x y => bif f x == y then some y else none
      have hs : Computable₂ search :=
        hg.cond (Computable.option_some.comp Computable.snd) (Computable.const none)
      apply (Partrec.rfindOpt hs).of_eq_tot
      intro x
      have hex : (Nat.rfindOpt (search x)).Dom := Nat.rfindOpt_dom.mpr ⟨f x, f x, by simp [search]⟩
      let result := (Nat.rfindOpt (search x)).get hex
      have hresult : result ∈ Nat.rfindOpt (search x) := Part.get_mem hex
      obtain ⟨i, hi⟩ := Nat.rfindOpt_spec hresult
      have hEq : f x = result := by
        by_cases h : f x = i
        · simpa [search, h] using hi
        · have hb : (f x == i) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp h)
          simp [search, hb] at hi
      simpa [hEq] using hresult
  · intro x y
    simp only [oneBitGraph, beq_iff_eq]
    constructor
    · intro h
      have hs := Nat.sum_map_two_pow_bitIndices (n := y)
      simpa [h] using hs
    · rintro rfl
      exact Nat.bitIndices_two_pow _
  · intro c k
    have ht := tendsto_pow_const_div_const_pow_of_one_lt k (show (1 : ℝ) < 2 by norm_num)
    have he := (tendsto_const_nhds.mul ht :
      Tendsto (fun n : ℕ => 2 * (c : ℝ) * ((n : ℝ)^k / 2^n)) atTop (𝓝 (2 * (c : ℝ) * 0)))
    rw [mul_zero] at he
    obtain ⟨n, hn⟩ := (he.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
    have hineq := hn (n + 1) (by omega)
    have hc : 2 * (c * (n + 1)^k) < 2^(n + 1) := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at hineq
      rw [one_mul, mul_assoc] at hineq
      exact_mod_cast hineq
    exact ⟨2 ^ n, by rw [Nat.size_pow, Nat.size_pow]; rw [pow_succ, mul_comm (2 ^ n) 2] at hc; omega⟩
