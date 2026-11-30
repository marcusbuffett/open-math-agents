import OMAStatements.S_mo_325850

open OMA.S_mo_325850 Set

theorem OMA.solution : type_of% @OMA.S_mo_325850.main := by
  intro n g s
  let E := EuclideanSpace ℝ (Fin n)
  let A := convexMinorants (g s)
  have hcont (h : E → ℝ) (hh : ConvexOn ℝ univ h) : Continuous h :=
    continuousOn_univ.mp (hh.continuousOn isOpen_univ)
  refine ⟨?_, ?_⟩
  · intro x
    apply le_antisymm
    · apply iSup_le
      intro h
      exact le_iSup (fun a : {a : A // LowerSemicontinuous a.val} =>
        (a.val.val x : EReal)) ⟨h, (hcont h.val h.property.1).lowerSemicontinuous⟩
    · exact iSup_le fun h => le_iSup (fun a : A => (a.val x : EReal)) h.val
  · rintro ⟨h₀, hh₀⟩
    let vals (x : E) := {y : ℝ | ∃ h : A, h.val x = y}
    let h (x : E) := sSup (vals x)
    have hne (x : E) : (vals x).Nonempty := ⟨h₀ x, ⟨h₀, hh₀⟩, rfl⟩
    have hbound (x : E) : g s x ∈ upperBounds (vals x) := by
      rintro _ ⟨a, rfl⟩
      exact a.property.2 x
    have hb (x : E) : BddAbove (vals x) := ⟨g s x, hbound x⟩
    have hupper (a : A) (x : E) : a.val x ≤ h x :=
      le_csSup (hb x) ⟨a, rfl⟩
    have hcv : ConvexOn ℝ univ h := by
      refine ⟨convex_univ, ?_⟩
      intro x hx y hy a b ha hb' hab
      apply csSup_le (hne _)
      rintro _ ⟨f, rfl⟩
      exact (f.property.1.2 hx hy ha hb' hab).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hupper f x) ha)
          (mul_le_mul_of_nonneg_left (hupper f y) hb'))
    refine ⟨h, ⟨⟨hcv, fun x => csSup_le (hne x) (hbound x)⟩, ?_⟩,
      hcont h hcv, ?_⟩
    · intro a ha
      exact hupper ⟨a, ha⟩
    · intro x
      have hh : h ∈ A := ⟨hcv, fun x => csSup_le (hne x) (hbound x)⟩
      exact le_antisymm (le_iSup (fun a : A => (a.val x : EReal)) ⟨h, hh⟩)
        (iSup_le fun a => EReal.coe_le_coe_iff.mpr (hupper a x))
