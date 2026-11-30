import OMAStatements.S_mo_218623

open OMA.S_mo_218623

theorem OMA.solution : type_of% @OMA.S_mo_218623.main := by
  intro xs
  let term (ys : List ℕ) : ℕ →₀ ℤ :=
    Finsupp.single (ys.foldr Nat.lcm 1) ((-1 : ℤ) ^ ys.length)
  have htable (xs : List ℕ) : lcmTable xs = (xs.sublists'.map term).sum := by
    induction xs with
    | nil => simp [lcmTable, List.sublists'_nil, term]
    | cons a xs ih =>
      change lcmTable xs - (lcmTable xs).mapDomain (Nat.lcm a) = _
      have hs (ys : List ℕ) :
          term (a :: ys) = -(Finsupp.mapDomain.addMonoidHom (Nat.lcm a) (term ys)) := by
        simp [term, pow_succ, Finsupp.single_neg]
      rw [ih, List.sublists'_cons, List.map_append, List.sum_append, List.map_map]
      let shift : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (Nat.lcm a)
      have hm : xs.sublists'.map (term ∘ List.cons a) =
          (((xs.sublists'.map term).map shift).map Neg.neg) := by
        simp only [List.map_map]
        exact congrArg (fun f : List ℕ → ℕ →₀ ℤ => xs.sublists'.map f) (funext hs)
      rw [hm, ← List.sum_neg, ← map_list_sum, sub_eq_add_neg]
      rfl
  let v (d : ℕ) : ℤ →+ ℚ :=
    { toFun := fun c => (c : ℚ) / d
      map_zero' := by simp
      map_add' := by intro x y; push_cast; rw [add_div] }
  let read : (ℕ →₀ ℤ) →+ ℚ := Finsupp.liftAddHom v
  have hterm (ys : List ℕ) :
      read (term ys) = (-1 : ℚ) ^ ys.length / ((ys.foldr Nat.lcm 1 : ℕ) : ℚ) := by
    simp [read, term, v, Finsupp.liftAddHom_apply]
  unfold density
  change 1 - read (lcmTable xs) = _
  rw [htable, map_list_sum]
  simp [List.map_map, Function.comp_def, hterm]
