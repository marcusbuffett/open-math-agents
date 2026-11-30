import OMAStatements.S_mo_462317
import Mathlib

open OMA.S_mo_462317

theorem OMA.solution : type_of% @OMA.S_mo_462317.main := by
  constructor
  · intro L _ _ a b c hab h
    calc
      a = a ⊓ (b ⊔ c) := (inf_eq_left.mpr h).symm
      _ = a ⊓ c := by rw [inf_sup_left, hab, bot_sup_eq]
      _ ≤ c := inf_le_right
  · intro a b c h
    have hc : a ∣ b * c → a ∣ c := fun hbc =>
      Int.dvd_of_dvd_mul_right_of_gcd_one hbc h
    exact ⟨⟨fun hbc => dvd_trans (hc hbc) (Int.dvd_lcm_right b c),
      fun hlcm => dvd_trans hlcm (Int.lcm_dvd_mul b c)⟩, hc⟩
