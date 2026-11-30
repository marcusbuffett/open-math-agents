import OMAStatements.S_mo_431330

open FreeGroup OMA.S_mo_431330

private theorem positive_reduced {α : Type} [DecidableEq α] (l : List α) :
    reduce (l.map (fun i => (i, true))) = l.map (fun i => (i, true)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, reduce.cons, ih]
    cases l <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_431330.main := by
  classical
  intro n r
  let G := FreeGroup (Fin (n + 1))
  let W := {g : G // norm g ≤ r + 1}
  let Code := Fin (r + 2) × (Fin (r + 1) → Fin (n + 1) × Bool)
  let enc : W → Code := fun g =>
    (⟨g.val.toWord.length, Nat.lt_succ_of_le g.property⟩, fun i => g.val.toWord.getD i (0, false))
  have enc_inj : Function.Injective enc := by
    intro g h he
    apply Subtype.ext
    apply toWord_injective
    have hlen : g.val.toWord.length = h.val.toWord.length :=
      congrArg (fun c : Code => c.1.val) he
    apply List.ext_getElem hlen
    intro i hi hj
    have hi' : i < r + 1 := lt_of_lt_of_le hi g.property
    have he' := congrArg (fun c : Code => c.2 ⟨i, hi'⟩) he
    simpa only [enc, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using he'
  let _ : Finite W := Finite.of_injective enc enc_inj
  let B := {f : Fin (n + 1) → W //
    ∃ e : G ≃* G, ∀ i, (f i).val = e (of i)}
  let toSet : B → BasisSets n (r + 1) := fun b =>
    ⟨Set.range (fun i => (b.val i).val),
      ⟨b.property.choose, congrArg Set.range (funext b.property.choose_spec)⟩,
      by rintro _ ⟨i, rfl⟩; exact (b.val i).property⟩
  have hsurj : Function.Surjective toSet := by
    rintro ⟨S, ⟨e, rfl⟩, hS⟩
    exact ⟨⟨fun i => ⟨e (of i), hS _ ⟨i, rfl⟩⟩, e, fun _ => rfl⟩, rfl⟩
  let _ : Finite B := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Finite (BasisSets n (r + 1)) := Finite.of_surjective toSet hsurj
  have hupper : Nat.card (BasisSets n (r + 1)) ≤ Nat.card (Fin (n + 1) → Code) := by
    apply (Nat.card_le_card_of_surjective toSet hsurj).trans
    apply Nat.card_le_card_of_injective (fun (b : B) i => enc (b.val i))
    intro a b h
    exact Subtype.ext (funext fun i => enc_inj (congrFun h i))
  constructor
  · let word (u : Fin r → Fin n) : List (Fin (n + 1)) := List.ofFn (fun i => (u i).succ)
    let evalWord (u : Fin r → Fin n) : G := mk ((word u).map (fun i => (i, true)))
    let gens (u : Fin r → Fin n) : Fin (n + 1) → G :=
      Fin.cases (of 0 * evalWord u) (fun j => of j.succ)
    let back (u : Fin r → Fin n) : Fin (n + 1) → G :=
      Fin.cases (of 0 * (evalWord u)⁻¹) (fun j => of j.succ)
    have fixes (u : Fin r → Fin n) (v : Fin (n + 1) → G)
        (hv : ∀ j : Fin n, v j.succ = of j.succ) :
        lift v (evalWord u) = evalWord u := by
      change lift v (mk ((word u).map _)) = mk ((word u).map _)
      conv_rhs => rw [← lift_of_apply (mk ((word u).map (fun i => (i, true))))]
      simp only [lift_mk, List.map_map]
      congr 1
      apply List.map_congr_left
      simp [word, hv]
    have hcomps (u : Fin r → Fin n) :
        (lift (gens u)).comp (lift (back u)) = MonoidHom.id G ∧
        (lift (back u)).comp (lift (gens u)) = MonoidHom.id G := by
      constructor <;> apply FreeGroup.ext_hom <;> intro i <;> refine Fin.cases ?_ (fun j => ?_) i
      · simp [gens, back, mul_assoc, fixes u (gens u) (fun _ => rfl)]
        rfl
      · simp [gens, back]
        rfl
      · simp [gens, back, mul_assoc, fixes u (back u) (fun _ => rfl)]
        change (of (0 : Fin (n + 1))) * ((evalWord u)⁻¹ * evalWord u) = of 0
        rw [inv_mul_cancel, mul_one]
      · simp [gens, back]
        rfl
    let e (u : Fin r → Fin n) : G ≃* G :=
      { toFun := lift (gens u)
        invFun := lift (back u)
        left_inv := fun g => DFunLike.congr_fun (hcomps u).2 g
        right_inv := fun g => DFunLike.congr_fun (hcomps u).1 g
        map_mul' := map_mul _ }
    have hword (u : Fin r → Fin n) : (gens u 0).toWord =
        ((0 : Fin (n + 1)) :: word u).map (fun i => (i, true)) := by
      change (of 0 * evalWord u).toWord = _
      rw [toWord_mul, toWord_of]
      simp only [evalWord, toWord_mk, positive_reduced, List.singleton_append]
      exact positive_reduced (0 :: word u)
    let fam (u : Fin r → Fin n) : BasisSets n (r + 1) :=
      ⟨Set.range (gens u), ⟨e u, by congr 1; funext i; exact (lift_apply_of).symm⟩, by
        rintro _ ⟨i, rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [FreeGroup.norm, hword, word]
        · simp [gens]⟩
    have hInj : Function.Injective fam := by
      intro u v huv
      have hrange : Set.range (gens u) = Set.range (gens v) := congrArg Subtype.val huv
      have hmem : gens u 0 ∈ Set.range (gens v) := hrange ▸ Set.mem_range_self 0
      obtain ⟨j, hj⟩ := hmem
      have heq : gens v 0 = gens u 0 := by
        revert hj
        refine Fin.cases (fun h => h) (fun i h => ?_) j
        have hw := congrArg toWord h
        rw [hword] at hw
        simp only [gens, Fin.cases_succ, toWord_of, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hw
        exact (Fin.succ_ne_zero _ hw.1.1).elim
      have hw := congrArg toWord heq
      rw [hword, hword] at hw
      simp only [List.map_cons, List.cons.injEq, true_and] at hw
      have hlist : word v = word u := by
        simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hw
      funext i
      have hi := congrArg (fun l : List (Fin (n + 1)) => l.getD i 0) hlist
      simpa [word, List.getD_eq_getElem] using hi.symm
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective fam hInj
  · simpa [Code, Nat.card_eq_fintype_card, mul_comm 2] using hupper
