import OMAStatements.S_mo_454973

open OMA.S_mo_454973
open scoped BigOperators

private instance {n : ℕ} (f : Fin n → Fin n → Fin n) : Decidable (Latin f) := by
  unfold Latin
  infer_instance

private instance {n : ℕ} (T : Equiv.Perm (Square n)) : Decidable (WellMixing T) := by
  unfold WellMixing
  infer_instance

private def plus (x y : Fin 3) := x+y
private def minus (x y : Fin 3) := x+x+y

private def representative : Equiv.Perm (Square 3) where
  toFun p := (plus p.1 p.2, minus p.1 p.2)
  invFun p := (p.2-p.1, p.1+p.1-p.2)
  left_inv := by decide
  right_inv := by decide

private theorem classifyRow :
    ∀ a b c : Fin 3, (a ≠ 0 ∧ b ≠ 1 ∧ c ≠ 2 ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c) →
    (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) := by
  decide

private theorem classifiedLatin
    (f : Fin 3 → Fin 3 → Fin 3) (hf : Latin f) (h0 : ∀ y, f 0 y = y) :
      f = plus ∨ f = minus := by
  have off (x y : Fin 3) (hx : x ≠ 0) : f x y ≠ y :=
    fun h => hx (hf.2 y x 0 (h.trans (h0 y).symm))
  have row (x y z : Fin 3) (hne : y ≠ z) : f x y ≠ f x z :=
    fun h => hne (hf.1 x y z h)
  have hne : f 1 0 ≠ f 2 0 :=
    fun h => (by decide : (1 : Fin 3) ≠ 2) (hf.2 0 1 2 h)
  rcases classifyRow (f 1 0) (f 1 1) (f 1 2)
      ⟨off 1 0 (by decide), off 1 1 (by decide), off 1 2 (by decide),
        row 1 0 1 (by decide), row 1 1 2 (by decide), row 1 0 2 (by decide)⟩ with
    ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
  rcases classifyRow (f 2 0) (f 2 1) (f 2 2)
      ⟨off 2 0 (by decide), off 2 1 (by decide), off 2 2 (by decide),
        row 2 0 1 (by decide), row 2 1 2 (by decide), row 2 0 2 (by decide)⟩ with
    ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
  · exact (hne (ha.trans hp.symm)).elim
  · left
    funext x y
    fin_cases x <;> fin_cases y <;>
      first | exact h0 _ | exact ha | exact hb | exact hc | exact hp | exact hq | exact hr
  · right
    funext x y
    fin_cases x <;> fin_cases y <;>
      first | exact h0 _ | exact ha | exact hb | exact hc | exact hp | exact hq | exact hr
  · exact (hne (ha.trans hp.symm)).elim

set_option maxRecDepth 10000 in
private theorem noOrderTwo :
    ∀ f : Square 2 → Square 2,
      (∀ x y, f x = f y → x = y) →
      ¬ (Latin (fun x y => (f (x, y)).1) ∧ Latin (fun x y => (f (x, y)).2)) := by
  decide

private theorem isotopic_self {n : ℕ} (T : Equiv.Perm (Square n)) : Isotopic T T := by
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _,
    Or.inl rfl, Or.inl rfl, ?_⟩
  ext p <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_454973.main := by
  refine ⟨?_, ?_, representative, by decide, ?_⟩
  · intro n hn
    have hn' : n = 0 ∨ n = 1 := by omega
    have h : WellMixing (Equiv.refl (Square n)) := by rcases hn' with rfl | rfl <;> decide
    refine ⟨Equiv.refl _, h, fun S _ => ?_⟩
    have hS : S = Equiv.refl _ := by
      have hsub : Subsingleton (Square n) := by
        rcases hn' with rfl | rfl <;> infer_instance
      apply Equiv.ext
      intro p
      exact Subsingleton.elim _ _
    rw [hS]
    exact isotopic_self _
  · intro T h
    exact noOrderTwo T (fun _ _ h => T.injective h) ⟨h.1, h.2.1⟩
  · intro T hT
    let e₁ := Equiv.ofBijective (fun y => (T (0, y)).1)
      (Function.Injective.bijective_of_finite
        (f := fun y => (T (0, y)).1) (fun _ _ he => hT.1.1 0 _ _ he))
    let e₂ := Equiv.ofBijective (fun y => (T (0, y)).2)
      (Function.Injective.bijective_of_finite
        (f := fun y => (T (0, y)).2) (fun _ _ he => hT.2.1.1 0 _ _ he))
    let U : Equiv.Perm (Square 3) := T.trans (Equiv.prodCongr e₁.symm e₂.symm)
    let L (x y : Fin 3) := (U (x,y)).1
    let R (x y : Fin 3) := (U (x,y)).2
    have hL : Latin L := by
      constructor
      · intro x y z he
        exact hT.1.1 x y z (e₁.symm.injective he)
      · intro x y z he
        exact hT.1.2 x y z (e₁.symm.injective he)
    have hR : Latin R := by
      constructor
      · intro x y z he
        exact hT.2.1.1 x y z (e₂.symm.injective he)
      · intro x y z he
        exact hT.2.1.2 x y z (e₂.symm.injective he)
    have hnormalizedL (y : Fin 3) : L 0 y = y := e₁.symm_apply_apply y
    have hnormalizedR (y : Fin 3) : R 0 y = y := e₂.symm_apply_apply y
    have hne : L ≠ R := by
      intro h
      have hp (p : Square 3) : (U p).1 = (U p).2 := congrFun (congrFun h p.1) p.2
      obtain ⟨p, hp'⟩ := U.surjective (0, 1)
      simpa [hp'] using hp p
    rcases classifiedLatin L hL hnormalizedL with hL' | hL' <;>
      rcases classifiedLatin R hR hnormalizedR with hR' | hR'
    · exact (hne (hL'.trans hR'.symm)).elim
    · refine ⟨e₁.symm, e₂.symm, Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _,
        Or.inl rfl, Or.inl rfl, ?_⟩
      apply Equiv.ext
      rintro ⟨x, y⟩
      change (plus x y, minus x y) = (L x y, R x y)
      rw [hL', hR']
    · refine ⟨e₁.symm, e₂.symm, Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.prodComm _ _,
        Or.inl rfl, Or.inr rfl, ?_⟩
      apply Equiv.ext
      rintro ⟨x, y⟩
      change (plus x y, minus x y) = (R x y, L x y)
      rw [hL', hR']
    · exact (hne (hL'.trans hR'.symm)).elim
