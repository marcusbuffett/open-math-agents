import OMAStatements.S_mo_408019

open OMA.S_mo_408019
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_408019.main := by
  intro W H X Y _ _ _ _ α β f b hcomm
  have hsq (w : W) : β (f w) = b (α w) := DFunLike.congr_fun hcomm w
  constructor
  · rintro ⟨lift, hl, hr⟩
    have hla (w : W) : lift (α w) = f w := DFunLike.congr_fun hl w
    have hlb (h : H) : β (lift h) = b h := DFunLike.congr_fun hr h
    refine ⟨fun h ↦ ⟨lift h, hlb h⟩, fun w hw ↦ ?_, ?_⟩
    · rw [← hla, hw, map_one]
    · intro t ht htf
      let d (h : H) : β.ker := ⟨lift h * (t h)⁻¹, by
        simp [MonoidHom.mem_ker, hlb, ht]⟩
      refine ⟨d, fun w ↦ Subtype.ext (by simp [d, hla, htf]), fun u v ↦ ?_⟩
      change ((lift u * (t u)⁻¹) * (t u * (lift v * (t v)⁻¹) * (t u)⁻¹) *
        (t u * t v * (t (u * v))⁻¹)) = lift (u * v) * (t (u * v))⁻¹
      rw [map_mul]
      group
  · rintro ⟨himage, hker, hc⟩
    classical
    have hfiber (w z : W) (h : α w = α z) : f w = f z := by
      have hh : α (w * z⁻¹) = 1 := by simp [h]
      have he := hker (w * z⁻¹) hh
      simpa [mul_inv_eq_one] using he
    let t (h : H) : X := if ha : ∃ w, α w = h then f ha.choose else (himage h).choose
    have htt (h : H) : β (t h) = b h := by
      by_cases ha : ∃ w, α w = h
      · dsimp [t]
        rw [dif_pos ha, hsq, ha.choose_spec]
      · dsimp [t]
        rw [dif_neg ha]
        exact (himage h).choose_spec
    have htα (w : W) : t (α w) = f w := by
      have ha : ∃ z, α z = α w := ⟨w, rfl⟩
      dsimp [t]
      rw [dif_pos ha]
      exact hfiber _ _ ha.choose_spec
    obtain ⟨d, hd, hadd⟩ := hc t htt htα
    let k (h : H) : X := d h * t h
    have kmul (u v : H) : k (u * v) = k u * k v := by
      calc
        k (u * v) = (d u : X) * (t u * d v * (t u)⁻¹) *
            (t u * t v * (t (u * v))⁻¹) * t (u * v) := by rw [hadd]
        _ = k u * k v := by dsimp [k]; group
    have kone : k 1 = 1 := by
      have hh := kmul 1 1
      rw [one_mul] at hh
      exact (mul_left_cancel (show k 1 * k 1 = k 1 * 1 by simpa using hh.symm))
    refine ⟨{ toFun := k, map_one' := kone, map_mul' := kmul }, ?_, ?_⟩
    · ext w
      change k (α w) = f w
      simp [k, hd, htα]
    · ext h
      change β (k h) = b h
      simp [k, MonoidHom.mem_ker.mp (d h).property, htt]
