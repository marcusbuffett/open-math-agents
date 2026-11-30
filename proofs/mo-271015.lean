import OMAStatements.S_mo_271015

open OMA.S_mo_271015

private noncomputable def threshold {α : Type} (t : ℝ) (f : α → ℝ) (a : α) : Bool :=
  decide (t ≤ f a)

private theorem scoreBound {α : Type} {m : ℕ} (x : Fin m → α) (ε : Fin m → Bool)
    (F : Set (α → ℝ)) (hr : ∀ f ∈ F, ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove (score x ε '' F) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      split <;> simp_all only [one_mul, neg_mul, neg_le_iff_add_nonneg]
      · exact (hr f hf (x i)).2
      · have := (hr f hf (x i)).1
        linarith
    _ = _ := by simp

private theorem gridBound (q : ℕ) (hq : 0 < q) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    let z := (∑ j ∈ Finset.range q, BoolVal (decide (((j : ℝ) + 1) / q ≤ y))) / (q : ℝ)
    z ≤ y ∧ y ≤ z + 1 / q := by
  dsimp only
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let k := ⌊(q : ℝ) * y⌋₊
  have hk : k ≤ q := Nat.floor_le_of_le (by nlinarith [hy.2])
  have hs :
      (∑ j ∈ Finset.range q, BoolVal (decide (((j : ℝ) + 1) / q ≤ y))) = k := by
    simp only [BoolVal, decide_eq_true_eq]
    rw [← Finset.sum_filter]
    have hsets : (Finset.range q).filter (fun j : ℕ => ((j : ℝ) + 1) / q ≤ y) = Finset.range k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      rw [div_le_iff₀ hq', mul_comm y, ← Nat.cast_one (R := ℝ), ← Nat.cast_add,
        ← Nat.le_floor_iff (mul_nonneg hq'.le hy.1)]
      omega
    rw [hsets]
    simp
  rw [hs]
  refine ⟨(div_le_iff₀ hq').mpr ?_, ?_⟩
  · rw [mul_comm]
    exact Nat.floor_le (mul_nonneg hq'.le hy.1)
  · rw [← add_div, le_div_iff₀ hq', mul_comm]
    exact (Nat.lt_floor_add_one ((q : ℝ) * y)).le

theorem OMA.solution : type_of% @OMA.S_mo_271015.main := by
  intro α _ m d hm x C hVC F hF hRange hPseudo
  classical
  let K := C * Real.sqrt ((d : ℝ) / m)
  let W : ℝ := (2 : ℝ) ^ m * m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hW : 0 < W := mul_pos (by positivity) hm'
  have hurt : ∀ q : ℕ, 0 < q → rad x F ≤ K + 1 / q := by
    intro q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    let t (j : ℕ) : ℝ := ((j : ℝ) + 1) / q
    let G (j : ℕ) := threshold (t j) '' F
    let G' (j : ℕ) := (fun (g : α → Bool) a => BoolVal (g a)) '' G j
    have hRad (j : ℕ) : rad x (G' j) ≤ K := by
      apply hVC (G j) (hF.image _)
      intro s hs
      apply hPseudo s (fun _ => t j)
      intro a ha
      obtain ⟨_, ⟨f, hf, rfl⟩, he⟩ := hs a ha
      refine ⟨f, hf, fun y hy => ?_⟩
      have ht := he y hy
      change decide (t j ≤ f y) = decide (y ∈ a) at ht
      exact decide_eq_decide.mp ht
    have hG (j : ℕ) : ∀ g ∈ G' j, ∀ a, g a ∈ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨g, _, rfl⟩ a
      cases h : g a <;> simp [BoolVal, h]
    have hbest (ε : Fin m → Bool) :
        best x ε F ≤ (∑ j ∈ Finset.range q, best x ε (G' j)) / q + m / q := by
      apply csSup_le (hF.image _)
      rintro _ ⟨f, hf, rfl⟩
      let b (j : ℕ) (a : α) := BoolVal (threshold (t j) f a)
      have hb (j : ℕ) : b j ∈ G' j := ⟨threshold (t j) f, ⟨f, hf, rfl⟩, rfl⟩
      have hpoint (i : Fin m) :
          (if ε i then (1 : ℝ) else -1) * f (x i) ≤
            (∑ j ∈ Finset.range q, (if ε i then (1 : ℝ) else -1) * b j (x i)) / q + 1 / q := by
        have h := gridBound q hq (f (x i)) (hRange f hf (x i))
        change ((∑ j ∈ Finset.range q, b j (x i)) / q ≤ f (x i)) ∧
          (f (x i) ≤ (∑ j ∈ Finset.range q, b j (x i)) / q + 1 / q) at h
        rw [← Finset.mul_sum, mul_div_assoc]
        cases hε : ε i
        · simp only [Bool.false_eq_true, if_false, neg_one_mul]
          linarith [h.1, show (0 : ℝ) ≤ 1 / q by positivity]
        · simpa [hε] using h.2
      calc
        score x ε f ≤ ∑ i : Fin m,
            ((∑ j ∈ Finset.range q, (if ε i then (1 : ℝ) else -1) * b j (x i)) / q + 1 / q) :=
          Finset.sum_le_sum fun i _ => hpoint i
        _ = (∑ j ∈ Finset.range q, score x ε (b j)) / q + m / q := by
          simp only [score, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.sum_comm]
          ring
        _ ≤ _ := by
          gcongr with j hj
          exact le_csSup (scoreBound x ε (G' j) (hG j)) ⟨b j, hb j, rfl⟩
    apply (div_le_iff₀ hW).mpr
    calc
      _ ≤ ∑ ε : Fin m → Bool, ((∑ j ∈ Finset.range q, best x ε (G' j)) / q + m / q) :=
        Finset.sum_le_sum fun ε _ => hbest ε
      _ = (∑ j ∈ Finset.range q, ∑ ε : Fin m → Bool, best x ε (G' j)) / q +
          (2 : ℝ) ^ m * (m / q) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm]
        simp [nsmul_eq_mul]
      _ ≤ (∑ _ ∈ Finset.range q, K * W) / q + (2 : ℝ) ^ m * (m / q) := by
        gcongr with j hj
        exact (div_le_iff₀ hW).mp (hRad j)
      _ = (K + 1 / q) * W := by
        simp [nsmul_eq_mul, W]
        field_simp
  change rad x F ≤ K
  by_contra! h
  obtain ⟨q, hq⟩ := exists_nat_gt (max (1 : ℝ) (1 / (rad x F - K)))
  have hq0 : 0 < q := by
    have hp : (0 : ℝ) < q := zero_lt_one.trans ((le_max_left _ _).trans_lt hq)
    exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hp : 1 / (rad x F - K) < q := (le_max_right _ _).trans_lt hq
  have hsmall : 1 / (q : ℝ) < rad x F - K := by
    apply (div_lt_iff₀ hq').mpr
    have he := (div_lt_iff₀ (sub_pos.mpr h)).mp hp
    nlinarith
  linarith [hurt q hq0]
