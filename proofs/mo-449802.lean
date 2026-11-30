import OMAStatements.S_mo_449802

open OMA.S_mo_449802

theorem OMA.solution : type_of% @OMA.S_mo_449802.main := by
  classical
  intro G _ x
  constructor
  · intro hc
    constructor
    · rintro ⟨g, hne, _⟩ hx
      have he := Subgroup.mem_center_iff.mp hx g
      apply hne
      rw [mul_assoc, he, ← mul_assoc, inv_mul_cancel, one_mul]
    · intro hn
      obtain ⟨g, hg⟩ := not_forall.mp (mt Subgroup.mem_center_iff.mpr hn)
      have hne : g ≠ x⁻¹ * g * x := by
        intro h
        apply hg
        calc
          g * x = x * (x⁻¹ * g * x) := by group
          _ = x * g := congrArg (fun t => x * t) h.symm
      refine ⟨g, hne, ?_⟩
      have h := Subgroup.mem_center_iff.mp (hc g) g
      have hf : (x⁻¹ * g * x * g⁻¹) * g = x⁻¹ * g * x := by group
      change g * (x⁻¹ * g * x) = (x⁻¹ * g * x) * g
      calc
        g * (x⁻¹ * g * x) = g * ((x⁻¹ * g * x * g⁻¹) * g) := congrArg (g * ·) hf.symm
        _ = (g * (x⁻¹ * g * x * g⁻¹)) * g := (mul_assoc _ _ _).symm
        _ = ((x⁻¹ * g * x * g⁻¹) * g) * g := congrArg (· * g) h
        _ = (x⁻¹ * g * x) * g := congrArg (· * g) hf
  · rintro A hNormal hA ⟨a, ha⟩
    let b : A := ⟨x⁻¹ * (a : G) * x, by
      simpa using hNormal.conj_mem (a : G) a.property x⁻¹⟩
    exact ⟨a, ha, hA a b⟩
