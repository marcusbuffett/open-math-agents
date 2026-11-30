import OMAStatements.S_mo_214515

open OMA.S_mo_214515
open scoped BigOperators

private theorem eval_commGroup {α G : Type*} [CommGroup G] (v : α → G)
    (a : Term α) :
    Additive.ofMul (a.eval (· / ·) v) =
      Finsupp.liftAddHom (fun i => zmultiplesHom (Additive G) (Additive.ofMul (v i))) a.exponents := by
  induction a with
  | var i => simp [Term.eval, Term.exponents]
  | div a b ha hb =>
    change Additive.ofMul (a.eval (· / ·) v) - Additive.ofMul (b.eval (· / ·) v) = _
    rw [ha, hb, Term.exponents, map_sub]

private theorem test_eval {α : Type*} [DecidableEq α] (i : α) (a : Term α) :
    a.eval (· / ·) (fun j => if i = j then (2 : ℚ) else 1) =
      (2 : ℚ) ^ a.exponents i := by
  induction a with
  | var j => by_cases h : i = j <;>
      simp [Term.eval, Term.exponents, h]
  | div a b ha hb =>
    simp [Term.eval, Term.exponents, ha, hb, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]

private theorem eval_ward_exchange {α Q : Type*} [Nonempty Q]
    (op : Q → Q → Q) (hq : IsQuasigroup op) (hw : Ward op) (he : Exchange op)
    (a b : Term α) (hab : a.exponents = b.exponents) (v : α → Q) :
    a.eval op v = b.eval op v := by
  classical
  let R : Q → Equiv.Perm Q := fun y => Equiv.ofBijective (fun x => op x y) (hq.1 y)
  have hcomm : ∀ x ∈ Set.range R, ∀ y ∈ Set.range R, x * y = y * x := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    ext z
    exact he z y x
  let H := Subgroup.closure (Set.range R)
  let : IsMulCommutative H := Subgroup.isMulCommutative_closure hcomm
  let r : Q → H := fun y => ⟨R y, Subgroup.subset_closure ⟨y, rfl⟩⟩
  have hinj : Function.Injective r := by
    intro x y h
    let z : Q := Classical.choice inferInstance
    exact (hq.2 z).1 (congrArg (fun g : H => (g : Equiv.Perm Q) z) h)
  have hdiv (x y : Q) : r (op x y) = r x / r y := by
    apply Subtype.ext
    change R (op x y) = R x / R y
    apply (eq_div_iff_mul_eq').2
    ext z
    exact hw z y x
  have hterm (t : Term α) : r (t.eval op v) = t.eval (· / ·) (r ∘ v) := by
    induction t with
    | var i => rfl
    | div c d hc hd => simp [Term.eval, hdiv, hc, hd]
  apply hinj
  rw [hterm, hterm]
  open scoped IsMulCommutative in
  apply Additive.ofMul.injective
  rw [eval_commGroup, eval_commGroup, hab]

private theorem div_quasigroup (G : Type*) [Group G] : IsQuasigroup ((· / ·) : G → G → G) := by
  constructor
  · intro y
    exact (Equiv.divRight y).bijective
  · intro x
    exact (Equiv.divLeft x).bijective

theorem OMA.solution : type_of% @OMA.S_mo_214515.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro α a b
    have from_tests (h : ∀ v : α → ℚ, (∀ j, 0 < v j) →
        a.eval (· / ·) v = b.eval (· / ·) v) : a.exponents = b.exponents := by
      ext i
      have hi := h (fun j => if i = j then 2 else 1) (fun j => by split <;> norm_num)
      rw [test_eval, test_eval] at hi
      exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) hi
    have via_units (v : α → ℚ) (hv : ∀ j, 0 < v j) (t : Term α) :
        t.eval (· / ·) v = ↑(t.eval (· / ·) (fun j => Units.mk0 (v j) (ne_of_gt (hv j)))) := by
      induction t with
      | var j => rfl
      | div c d hc hd => simp [Term.eval, hc, hd, Units.val_div_eq_div_val]
    have to_tests (h : a.exponents = b.exponents) (v : α → ℚ) (hv : ∀ j, 0 < v j) :
        a.eval (· / ·) v = b.eval (· / ·) v := by
      let v' : α → ℚˣ := fun j => Units.mk0 (v j) (ne_of_gt (hv j))
      rw [via_units v hv a, via_units v hv b]
      change (↑(a.eval (· / ·) v') : ℚ) = ↑(b.eval (· / ·) v')
      apply congrArg (fun w : ℚˣ => (w : ℚ))
      apply Additive.ofMul.injective
      rw [eval_commGroup, eval_commGroup, h]
    refine ⟨⟨from_tests, to_tests⟩, ⟨?_, ?_⟩⟩
    · intro h Q _ op hq hw he v
      exact eval_ward_exchange op hq hw he a b h v
    · intro h
      let G := Multiplicative (α →₀ ℤ)
      let v : α → G := fun j => Multiplicative.ofAdd (Finsupp.single j 1)
      have hv := h G (· / ·) (div_quasigroup G)
        (fun x y z => by change x / y / (z / y) = x / z; exact div_div_div_cancel_right x z y)
        (fun x y z => by change x / y / z = x / z / y; exact div_right_comm x y z) v
      have aux (t : Term α) : t.eval (· / ·) v = Multiplicative.ofAdd t.exponents := by
        induction t with
        | var j => rfl
        | div c d hc hd =>
          change c.eval (· / ·) v / d.eval (· / ·) v = _
          rw [hc, hd]
          rfl
      rw [aux, aux] at hv
      exact Multiplicative.ofAdd.injective hv
  · refine ⟨ℤ, inferInstance, (· + ·), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro y
      exact (Equiv.addRight y).bijective
    · intro x
      exact (Equiv.addLeft x).bijective
    · intro x y z
      change x + y + z = x + z + y
      omega
    · intro h
      have hbad := h 0 1 0
      norm_num at hbad
  · let G := Equiv.Perm (Fin 3)
    refine ⟨G, inferInstance, (· / ·), div_quasigroup G, ?_, ?_⟩
    · intro x y z
      change x / y / (z / y) = x / z
      exact div_div_div_cancel_right x z y
    · intro h
      let y := Equiv.swap (0 : Fin 3) 1
      let z := Equiv.swap (1 : Fin 3) 2
      have hx := congrArg (fun g : G => g 0) (h 1 y z)
      exact (by decide : ((1 / Equiv.swap (0 : Fin 3) 1 / Equiv.swap 1 2 : G) 0) ≠
        ((1 / Equiv.swap (1 : Fin 3) 2 / Equiv.swap 0 1 : G) 0)) hx
