import OMAStatements.S_mo_47644

open OMA.S_mo_47644
open scoped BigOperators

open scoped InnerProductSpace

private noncomputable def t (a b : ℂ) : ℂ := by
  classical
  exact if a = 1 then b else if b = 1 then a else 0

private def le (a b : ℂ) : Prop := a = b ∨ a = 0 ∨ b = 1

private theorem trans_le {a b c : ℂ} : le a b → le b c → le a c := by
  rintro (rfl | ha | hb) h
  · exact h
  · exact Or.inr (Or.inl ha)
  · rcases h with (rfl | h | h)
    · exact Or.inr (Or.inr hb)
    · exact False.elim (one_ne_zero (hb.symm.trans h))
    · exact Or.inr (Or.inr h)

private theorem mono_left (a b c : ℂ) (h : le a b) : le (t a c) (t b c) := by
  rcases h with (rfl | rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by simp [t]))
  · by_cases ha : a = 1
    · simp [t, le, ha]
    · by_cases hc : c = 1 <;> simp [t, le, ha, hc]

private theorem t_comm (a b : ℂ) : t a b = t b a := by
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [t, ha, hb]

theorem OMA.solution : type_of% @OMA.S_mo_47644.main := by
  constructor
  · rintro ⟨C, hi, hc⟩
    have hu : C.order.le C.unit 0 := by simpa using hi 0
    have ht : C.order.le (C.tensor 0 0) 1 := by simpa using hc 1 0 1
    have h₁ : C.order.le 1 0 := C.order.le_trans _ _ _
      (by simpa [C.unit_right] using C.mono 1 1 C.unit 0 (C.order.le_refl 1) hu)
      (by simpa using hc 1 1 0)
    have h₀ : C.order.le 0 1 := C.order.le_trans _ _ _
      (by simpa [C.unit_right] using C.mono 0 0 C.unit 0 (C.order.le_refl 0) hu) ht
    exact one_ne_zero (C.order.le_antisymm _ _ h₁ h₀)
  · let C : ComplexBase := {
      order := {
        le := le
        le_refl := fun _ => Or.inl rfl
        le_trans := fun _ _ _ => trans_le
        le_antisymm := by
          intro a b h k
          rcases h with (h | rfl | rfl) <;> rcases k with (k | k | k) <;>
            simp_all }
      tensor := t
      unit := 1
      assoc := by
        intro a b c
        by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> by_cases hc : c = 1 <;>
          simp [t, ha, hb, hc]
      unit_left := by intro a; simp [t]
      unit_right := by intro a; by_cases h : a = 1 <;> simp [t, h]
      mono := by
        intro a b c d hab hcd
        apply trans_le (mono_left a b c hab)
        rw [t_comm b c, t_comm b d]
        exact mono_left c d b hcd }
    refine ⟨C, fun H _ _ _ => ⟨?_, ?_⟩⟩
    · intro x
      change le 1 (rayHom x x)
      have h : ‖x.rep‖ ≠ 0 := norm_ne_zero_iff.mpr x.rep_nonzero
      exact Or.inl (by
        simp [rayHom, inner_self_eq_norm_sq_to_K, pow_two, h])
    · have eq_ray (x y : Projectivization ℂ H) (h : rayHom x y = 1) : x = y := by
        have hr : ‖⟪x.rep, y.rep⟫_ℂ‖ / (‖x.rep‖ * ‖y.rep‖) = 1 := by
          change ((‖⟪x.rep, y.rep⟫_ℂ‖ / (‖x.rep‖ * ‖y.rep‖) : ℝ) : ℂ) = 1 at h
          exact_mod_cast h
        have hd := mul_ne_zero (norm_ne_zero_iff.mpr x.rep_nonzero)
          (norm_ne_zero_iff.mpr y.rep_nonzero)
        have he := (div_eq_iff hd).mp hr
        rw [one_mul] at he
        have hxy := (norm_inner_eq_norm_iff x.rep_nonzero y.rep_nonzero).mp he
        rw [← x.mk_rep, ← y.mk_rep]
        obtain ⟨r, _, hr⟩ := hxy
        exact ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨r, hr.symm⟩).symm
      intro x y z
      change le (t (rayHom x y) (rayHom y z)) (rayHom x z)
      by_cases hxy : rayHom x y = 1
      · have := eq_ray x y hxy
        subst y
        exact Or.inl (by simp [t, hxy])
      · by_cases hyz : rayHom y z = 1
        · have := eq_ray y z hyz
          subst z
          exact Or.inl (by simp [t, hxy, hyz])
        · exact Or.inr (Or.inl (by simp [t, hxy, hyz]))
