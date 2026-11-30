import OMAStatements.S_mo_338182
import Mathlib

open OMA.S_mo_338182

open scoped BigOperators ArithmeticFunction.sigma
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_338182.main := by
  intro n ho hn
  have hn0 : 0 < n := hn.2
  have hsum := (Nat.perfect_iff_sum_properDivisors hn0).mp hn
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at hsum
  have hs : n.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn1
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0.ne'⟩⟩
  have hNotSquarefree : ¬ Squarefree n := by
    intro hsf
    obtain ⟨p, hp⟩ := hs
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hprod := Nat.prod_primeFactors_of_squarefree hsf
    have hne : n.primeFactors ≠ {p} := by
      intro e
      rw [e, prod_singleton] at hprod
      exact hpp.not_perfect (hprod ▸ hn)
    have hq : ∃ q ∈ n.primeFactors.erase p, True := by
      by_contra! h
      apply hne
      refine eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => ?_⟩
      by_contra he
      exact h q (mem_erase.mpr ⟨he, hq⟩)
    obtain ⟨q, hq, _⟩ := hq
    have heven (r : ℕ) (hr : r ∈ n.primeFactors) : 2 ∣ 1 + r := by
      have hrd := Nat.dvd_of_mem_primeFactors hr
      obtain ⟨k, hk⟩ := hrd
      have hmod : n % 2 = 1 := Nat.odd_iff.mp ho
      have hrmod : r % 2 = 1 := by
        rw [hk, Nat.mul_mod] at hmod
        have := Nat.mod_lt r (by decide : 0 < 2)
        by_contra he
        have : r % 2 = 0 := by omega
        simp [this] at hmod
      omega
    have hfour : 4 ∣ (∏ r ∈ n.primeFactors, (1 + r)) := by
      rw [← insert_erase hp, prod_insert (notMem_erase _ _)]
      have hq2 := (heven q (mem_of_mem_erase hq)).trans (dvd_prod_of_mem (1 + ·) hq)
      exact mul_dvd_mul (heven p hp) hq2
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hn0.ne'
    have hfac (r : ℕ) (hr : r ∈ n.primeFactors) : n.factorization r = 1 :=
      Nat.factorization_eq_one_of_squarefree hsf (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr)
    have hformula : σ 1 n = ∏ r ∈ n.primeFactors, (1 + r) := by
      rw [hsigma]
      exact prod_congr rfl (fun r hr => by simp [hfac r hr, sum_range_succ])
    rw [← hformula, ArithmeticFunction.sigma_one_apply,
      (Nat.perfect_iff_sum_divisors_eq_two_mul hn0).mp hn] at hfour
    have := Nat.odd_iff.mp ho
    omega
  have hdRad : squarefreeRadical n ∣ n := Nat.prod_primeFactors_dvd n
  have hlRad : squarefreeRadical n < n := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hn0 hdRad) (fun e => hNotSquarefree ?_)
    rw [← e]
    unfold squarefreeRadical
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hne => ?_)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  have hgMem : greatestPrimeFactor n ∈ n.primeFactors := by
    unfold greatestPrimeFactor
    rw [← sup'_eq_sup hs id]
    exact max'_mem n.primeFactors hs
  have hgd := Nat.dvd_of_mem_primeFactors hgMem
  have hgp := Nat.prime_of_mem_primeFactors hgMem
  have hgLt : greatestPrimeFactor n < n :=
    lt_of_le_of_ne (Nat.le_of_dvd hn0 hgd) (fun h => hgp.not_perfect (by rwa [h]))
  have upper (b : ℕ) (hb : b ∣ n) (hlt : b < n) : sumBelow n b ≤ n - b := by
    have hbmem : b ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hb, hlt⟩
    have hsub : n.divisors.filter (· < b) ⊆ n.properDivisors.erase b := by
      intro d hd
      obtain ⟨hd, hdb⟩ := mem_filter.mp hd
      exact mem_erase.mpr ⟨hdb.ne, Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_divisors.mp hd).1, hdb.trans hlt⟩⟩
    have hle := sum_le_sum_of_subset hsub (f := id)
    have hcut := sum_erase_add (s := n.properDivisors) (f := id) hbmem
    change sumBelow n b ≤ ∑ d ∈ n.properDivisors.erase b, d at hle
    change (∑ d ∈ n.properDivisors.erase b, d) + b = ∑ d ∈ n.properDivisors, d at hcut
    omega
  refine ⟨?_, upper _ hgd hgLt, ?_, upper _ hdRad hlRad⟩
  · let S := n.primeFactors.filter (· < greatestPrimeFactor n)
    have hOne : 1 ∉ S := fun h => Nat.not_prime_one (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)
    have hsub : insert 1 S ⊆ n.divisors.filter (· < greatestPrimeFactor n) := by
      intro d hd
      rcases mem_insert.mp hd with rfl | hd
      · exact mem_filter.mpr ⟨by simp [hn0.ne'], hgp.one_lt⟩
      · obtain ⟨hd, hlt⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.dvd_of_mem_primeFactors hd, hn0.ne'⟩, hlt⟩
    simpa [S, sumBelow, sum_insert hOne] using sum_le_sum_of_subset hsub (f := id)
  · apply sum_le_sum_of_subset
    intro d hd
    obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd.trans hdRad, hn0.ne'⟩, hlt⟩
