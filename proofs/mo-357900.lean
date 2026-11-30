import OMAStatements.S_mo_357900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357900.main := by
  intro H G _ _ _ π _ hcentral g hg x hx
  have hpower : g ^ 2 = 1 := by rw [← hg, pow_orderOf_eq_one]
  have horder (y : H) (hy : π y = g) : orderOf y = 2 * orderOf (y ^ 2) := by
    have hdvd : 2 ∣ orderOf y := by simpa [hy, hg] using orderOf_map_dvd π y
    rw [orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) hdvd, Nat.mul_comm,
      Nat.div_mul_cancel hdvd]
  refine ⟨by simp [hx, hpower], horder x hx, ?_⟩
  have hsq (k : π.ker) : (x * (k : H)) ^ 2 = x ^ 2 * (k : H) ^ 2 :=
    (show Commute x (k : H) from Subgroup.mem_center_iff.mp (hcentral k.property) x).mul_pow 2
  ext n
  constructor
  · rintro ⟨y, hy, rfl⟩
    let k : π.ker := ⟨x⁻¹ * y, by simp [hx, hy]⟩
    have hyx : x * (k : H) = y := by simp [k]
    exact ⟨k, by rw [← hsq, hyx, ← horder y hy]⟩
  · rintro ⟨k, rfl⟩
    have hk : π (x * (k : H)) = g := by
      rw [map_mul, hx, MonoidHom.mem_ker.mp k.property, mul_one]
    exact ⟨x * (k : H), hk, by rw [horder _ hk, hsq]⟩
