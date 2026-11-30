import OMAStatements.S_mo_293020

open OMA.S_mo_293020

private theorem total_cons {k m : ℕ} (j : Fin (2 * k)) (x : Fin m → Fin (2 * k)) :
    total (Fin.cons j x) = face j + total x := by
  simp [total, Fin.sum_univ_succ]

private theorem card_total (k m : ℕ) (s : ℤ) :
    Nat.card {x : Fin m → Fin (2 * k) // total x = s} = ways k m s := by
  classical
  induction m generalizing s with
  | zero =>
    by_cases hs : s = 0
    · subst s
      have h : ∀ x : Fin 0 → Fin (2 * k), total x = 0 := fun _ => by simp [total]
      let e : {x : Fin 0 → Fin (2 * k) // total x = 0} ≃ (Fin 0 → Fin (2 * k)) :=
        Equiv.subtypeUnivEquiv h
      rw [Nat.card_congr e]
      simp [ways]
    · have he : IsEmpty {x : Fin 0 → Fin (2 * k) // total x = s} :=
        ⟨fun x => hs (by simpa [total] using x.property.symm)⟩
      simp [ways, hs]
  | succ m ih =>
    let e : {x : Fin (m + 1) → Fin (2 * k) // total x = s} ≃
        Σ j : Fin (2 * k), {x : Fin m → Fin (2 * k) // total x = s - face j} :=
      { toFun := fun x => ⟨x.val 0, ⟨Fin.tail x.val, by
          have h := x.property
          simp only [total, Fin.sum_univ_succ] at h
          change (∑ i : Fin m, face (x.val i.succ)) = s - face (x.val 0)
          omega⟩⟩
        invFun := fun x => ⟨Fin.cons x.1 x.2.val, by
          rw [total_cons, x.2.property]
          omega⟩
        left_inv := fun x => Subtype.ext (Fin.cons_self_tail x.val)
        right_inv := by
          rintro ⟨j, x⟩
          cases x
          rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    rw [ways]
    apply Finset.sum_congr rfl
    intro j _
    exact ih _

private theorem total_bounds {k m : ℕ} (x : Fin m → Fin (2 * k)) :
    -(m * (2 * (k : ℤ) - 1)) ≤ total x ∧ total x ≤ m * (2 * (k : ℤ) - 1) := by
  have hface (j : Fin (2 * k)) : -(2 * (k : ℤ) - 1) ≤ face j ∧ face j ≤ 2 * (k : ℤ) - 1 := by
    have hj := j.isLt
    dsimp [face]
    omega
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hface (x i)).1)
    simpa only [total, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg] using h
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hface (x i)).2)
    simpa only [total, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

private theorem mass_eq_zero_of_outside {k m : ℕ} {s : ℤ}
    (h : s ∉ Finset.Icc (-(m * (2 * (k : ℤ) - 1))) (m * (2 * (k : ℤ) - 1))) :
    mass k m s = 0 := by
  have he : IsEmpty {x : Fin m → Fin (2 * k) // total x = s} := ⟨fun x =>
    h (Finset.mem_Icc.mpr (x.property ▸ total_bounds x.val))⟩
  simp [mass]

theorem OMA.solution : type_of% @OMA.S_mo_293020.main := by
  refine ⟨card_total, ?_⟩
  intro n m k _
  let B := max (n : ℤ) (m * (2 * (k : ℤ) - 1))
  change (∑' s : ℤ, |mass 1 n s - mass k m s|) = ∑ s ∈ Finset.Icc (-B) B, _
  rw [tsum_eq_sum (s := Finset.Icc (-B) B)]
  · simp only [mass, card_total, Nat.cast_one, mul_one]
  · intro s hs
    have hc : mass 1 n s = 0 := mass_eq_zero_of_outside (by
      intro h
      have h' := Finset.mem_Icc.mp h
      simp at h'
      exact hs (Finset.mem_Icc.mpr ⟨(neg_le_neg (le_max_left _ _)).trans h'.1,
        h'.2.trans (le_max_left _ _)⟩))
    have hd : mass k m s = 0 := mass_eq_zero_of_outside (by
      intro h
      have h' := Finset.mem_Icc.mp h
      exact hs (Finset.mem_Icc.mpr ⟨(neg_le_neg (le_max_right _ _)).trans h'.1,
        h'.2.trans (le_max_right _ _)⟩))
    simp [hc, hd]
