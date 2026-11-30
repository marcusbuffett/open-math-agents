import OMAStatements.S_mo_235381

open MeasureTheory Set OMA.S_mo_235381
open scoped BoundedContinuousFunction

theorem OMA.solution : type_of% @OMA.S_mo_235381.main := by
  intro n hnonempty V W
  let X := EuclideanSpace ℝ (Fin n)
  let E (V : X →ᵇ ℝ) (u : X → ℝ) := (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2
  have hs (u : X → ℝ) (hu : u ∈ tests n) : Integrable (fun x => u x ^ 2) := by
    have hm : HasCompactSupport (fun x => u x ^ 2) := by
      simp only [pow_two]
      exact hu.2.1.mul_right (f' := u)
    exact (hu.1.continuous.pow _).integrable_of_hasCompactSupport hm
  have hV (P : X →ᵇ ℝ) (u : X → ℝ) (hu : u ∈ tests n) :
      Integrable (fun x => P x * u x ^ 2) := by
    have hm : HasCompactSupport (fun x => P x * u x ^ 2) := by
      simp only [pow_two, ← mul_assoc]
      exact hu.2.1.mul_left (f := fun x => P x * u x)
    exact (P.continuous.mul (hu.1.continuous.pow _)).integrable_of_hasCompactSupport hm
  have hb (P : X →ᵇ ℝ) : BddBelow (E P '' tests n) := by
    refine ⟨-‖P‖, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hi := integral_mono ((hs u hu).const_mul (-‖P‖)) (hV P u hu)
      (fun x => mul_le_mul_of_nonneg_right (P.neg_norm_le_apply x) (sq_nonneg _))
    have hn : (∫ x : X, ‖fderiv ℝ u x‖ ^ 2) ≥ 0 := integral_nonneg fun _ => sq_nonneg _
    rw [integral_const_mul, hu.2.2, mul_one] at hi
    exact hi.trans (le_add_of_nonneg_left hn)
  have comparison (P Q : X →ᵇ ℝ) (u : X → ℝ) (hu : u ∈ tests n) :
      E P u ≤ E Q u + ‖P - Q‖ := by
    have hpoint (x : X) : P x * u x ^ 2 ≤ Q x * u x ^ 2 + ‖P - Q‖ * u x ^ 2 := by
      have hh : P x - Q x ≤ ‖P - Q‖ := by
        exact (le_abs_self _).trans ((P - Q).norm_coe_le_norm x)
      calc
        _ ≤ (Q x + ‖P - Q‖) * u x ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = _ := add_mul _ _ _
    have hi := integral_mono (hV P u hu) ((hV Q u hu).add ((hs u hu).const_mul ‖P - Q‖)) hpoint
    let g : X → ℝ := fun x => Q x * u x ^ 2
    let h : X → ℝ := fun x => ‖P - Q‖ * u x ^ 2
    change (∫ x, P x * u x ^ 2) ≤ ∫ x, (g + h) x at hi
    have he : (∫ x, (g + h) x) = (∫ x, g x) + ∫ x, h x :=
      integral_add (hV Q u hu) ((hs u hu).const_mul _)
    rw [he] at hi
    dsimp [g, h] at hi
    rw [integral_const_mul, hu.2.2, mul_one] at hi
    dsimp [E]
    linarith
  have infComparison (P Q : X →ᵇ ℝ) : ground n P - ‖P - Q‖ ≤ ground n Q := by
    change _ ≤ sInf (E Q '' tests n)
    apply le_csInf (hnonempty.image (E Q))
    rintro _ ⟨u, hu, rfl⟩
    have hgl : ground n P ≤ E P u := csInf_le (hb P) ⟨u, hu, rfl⟩
    linarith [comparison P Q u hu]
  have h₁ := infComparison V W
  have h₂ := infComparison W V
  rw [norm_sub_rev] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩
