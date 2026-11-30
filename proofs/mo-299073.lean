import OMAStatements.S_mo_299073
import Mathlib

open OMA.S_mo_299073 Finset

private theorem coprime_test {a y : ℕ} (ha : 1 < a) :
    Nat.Coprime a (primorial y) ↔ y < a.minFac := by
  rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
  push Not
  constructor
  · rintro ⟨p, hp, hpa, hpy⟩
    have hmin : a.minFac ≤ p :=
      (Nat.le_minFac.mp (Or.inr le_rfl)) p hp hpa
    exact hmin.trans (hp.dvd_primorial_iff.mp hpy)
  · intro h
    have hp := Nat.minFac_prime (show a ≠ 1 by omega)
    exact ⟨a.minFac, hp, Nat.minFac_dvd _, hp.dvd_primorial_iff.mpr h⟩

theorem OMA.solution : type_of% @OMA.S_mo_299073.main := by
  constructor
  · intro a x y
    let t := Ioc y ((Icc 1 x).sup a)
    have hmem : ∀ n ∈ surviving a x y, (a n).minFac ∈ t := by
      intro n hn
      obtain ⟨hn, hlarge, hco⟩ := mem_filter.mp hn
      exact mem_Ioc.mpr ⟨(coprime_test hlarge).mp hco,
        (Nat.minFac_le (by omega)).trans (le_sup hn)⟩
    rw [card_eq_sum_card_fiberwise hmem]
    apply sum_congr rfl
    intro p hp
    congr 1
    ext n
    have hpy : y < p := (mem_Ioc.mp hp).1
    simp only [surviving, mem_filter]
    constructor
    · rintro ⟨⟨hn, hlarge, _⟩, heq⟩
      exact ⟨hn, hlarge, heq⟩
    · rintro ⟨hn, hlarge, heq⟩
      exact ⟨⟨hn, hlarge, (coprime_test hlarge).mpr (heq ▸ hpy)⟩, heq⟩
  · intro x y S hS
    obtain ⟨q, hqy, hq⟩ := Nat.exists_infinite_primes (y + 1)
    have hc : Nat.Coprime q (primorial y) :=
      hq.coprime_iff_not_dvd.mpr (fun hd => by have := hq.dvd_primorial_iff.mp hd; omega)
    let a := fun n => if n ∈ S then q else 1
    refine ⟨a, ?_, ?_, ?_⟩
    · intro n
      by_cases h : n ∈ S <;> simp [a, h, hq.pos]
    · intro N
      refine ⟨max N (x + 1), le_max_left _ _, ?_⟩
      have hn : max N (x + 1) ∉ S := by
        intro hm
        have hx := (mem_Icc.mp (hS hm)).2
        have hle := le_max_right N (x + 1)
        omega
      simp [a, hn]
    · ext n
      change n ∈ (Icc 1 x).filter _ ↔ n ∈ S
      by_cases h : n ∈ S
      · simpa [a, h, hq.one_lt, hS h] using hc
      · simp [a, h]
