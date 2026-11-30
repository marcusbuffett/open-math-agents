import OMAStatements.S_mo_478472
import Mathlib

open Polynomial OMA.S_mo_478472

theorem OMA.solution : type_of% @OMA.S_mo_478472.main := by
  intro g n hn
  have h₀ := Nat.mod_add_div n 65536
  have h₁ := Nat.mod_add_div (n / 65536) 65536
  have h₂ := Nat.mod_add_div (n / 65536 ^ 2) 65536
  have h₃ := Nat.mod_add_div (n / 65536 ^ 3) 65536
  simp only [Nat.div_div_eq_div_mul] at h₁ h₂ h₃
  norm_num at hn h₁ h₂ h₃
  have htop : n / 281474976710656 < 65536 := by omega
  have expansion :
      (65536 ^ 0 * (digit n 0 : ℕ) + 65536 ^ 1 * (digit n 1 : ℕ)) +
        (65536 ^ 2 * (digit n 2 : ℕ) + 65536 ^ 3 * (digit n 3 : ℕ)) = n := by
    change (65536 ^ 0 * (n / 65536 ^ 0 % 65536) +
      65536 ^ 1 * (n / 65536 ^ 1 % 65536)) +
      (65536 ^ 2 * (n / 65536 ^ 2 % 65536) +
      65536 ^ 3 * (n / 65536 ^ 3 % 65536)) = n
    norm_num
    omega
  unfold query table
  change ((((X ^ (65536 ^ 0 * (digit n 0 : ℕ)) %ₘ g) *
    (X ^ (65536 ^ 1 * (digit n 1 : ℕ)) %ₘ g)) %ₘ g) *
    (((X ^ (65536 ^ 2 * (digit n 2 : ℕ)) %ₘ g) *
    (X ^ (65536 ^ 3 * (digit n 3 : ℕ)) %ₘ g)) %ₘ g)) %ₘ g = _
  simp only [← mul_modByMonic, ← pow_add, expansion]
