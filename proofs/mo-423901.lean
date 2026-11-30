import OMAStatements.S_mo_423901
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_423901.main := by
  intro G _ Pminus Pplus w hne hinv hconj
  have hww : w * w = 1 := by
    calc
      _ = w⁻¹ * w := congrArg (· * w) hinv.symm
      _ = 1 := inv_mul_cancel w
  have hcancel (g : G) : w * (w * g * w) * w = g := by
    rw [← mul_assoc w (w * g) w, ← mul_assoc w w g, hww, one_mul,
      mul_assoc g w w, hww, mul_one]
  have hw : w ∉ Pplus := by
    intro hw'
    apply hne
    ext p
    constructor
    · intro hp
      have hp' : w * p * w ∈ Pplus := by
        change w * p * w ∈ (Pplus : Set G)
        rw [hconj]
        exact ⟨p, hp, rfl⟩
      simpa only [hcancel] using Pplus.mul_mem (Pplus.mul_mem hw' hp') hw'
    · intro hp
      have hp' : p ∈ (Pplus : Set G) := hp
      rw [hconj] at hp'
      obtain ⟨q, hq, rfl⟩ := hp'
      have hwminus : w ∈ Pminus := by
        have h : w ∈ (Pplus : Set G) := hw'
        rw [hconj] at h
        obtain ⟨r, hr, he⟩ := h
        have hrw : r = w := by
          change w * r * w = w at he
          calc
            r = w * (w * r * w) * w := (hcancel r).symm
            _ = w := by rw [he, hww, one_mul]
        exact hrw ▸ hr
      exact Pminus.mul_mem (Pminus.mul_mem hwminus hq) hwminus
  apply eq_empty_of_forall_notMem
  rintro x ⟨hx, p, hp, rfl⟩
  have hp' : w * p * w ∈ (Pplus : Set G) := by
    rw [hconj]
    exact ⟨p, hp, rfl⟩
  apply hw
  have hh := Pplus.mul_mem (Pplus.inv_mem hx) hp'
  change (w * p)⁻¹ * ((w * p) * w) ∈ Pplus at hh
  simpa only [inv_mul_cancel_left] using hh
