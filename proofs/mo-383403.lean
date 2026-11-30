import OMAStatements.S_mo_383403
import Mathlib

open OMA.S_mo_383403

theorem OMA.solution : type_of% @OMA.S_mo_383403.main := by
  classical
  intro C _ he s hs
  let f (n : ℕ) : ℂ := (cycleCoefficient C n : ℂ) * (n : ℂ) ^ (-s)
  have h0 : f 0 = 0 := by simp [f, cycleCoefficient]
  have h1 : f 1 = 1 := by simp [f, cycleCoefficient]
  have hmul {m n : ℕ} (h : m.Coprime n) : f (m * n) = f m * f n := by
    by_cases hm : m = 0
    · simp [hm, h0]
    by_cases hn : n = 0
    · simp [hn, h0]
    simp only [f, cycleCoefficient, hm, hn, mul_ne_zero hm hn, if_false]
    rw [Nat.factorization_mul_of_coprime h, Finsupp.prod_add_index_of_disjoint
      h.disjoint_primeFactors (fun p k => Nat.card (C p k))]
    simp only [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  rw [← EulerProduct.eulerProduct_tprod h1 hmul hs h0]
  congr 1
  funext p
  apply tsum_congr
  intro k
  have hp := p.property
  have hcoef : cycleCoefficient C ((p : ℕ) ^ k) = Nat.card (C p k) := by
    simp [cycleCoefficient, hp.ne_zero, hp.factorization_pow,
      Finsupp.prod_single_index, he]
  simp only [f, hcoef, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
  congr 2
  ring
