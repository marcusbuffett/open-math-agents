import OMAStatements.S_mo_253831

open scoped Matrix BigOperators

private lemma leaf_equations
    {V : Type} [Fintype V] (G : SimpleGraph (Bool ⊕ V)) [DecidableRel G.Adj]
    (hleaf : ∀ i, G.Adj (.inl false) i ↔ i = .inl true)
    (x : Bool ⊕ V → ℚ) :
    G.adjMatrix ℚ *ᵥ x = 0 ↔
      x (.inl true) = 0 ∧
      x (.inl false) = -(∑ j, G.adjMatrix ℚ (.inl true) (.inr j) * x (.inr j)) ∧
      ∀ i : V, ∑ j, G.adjMatrix ℚ (.inr i) (.inr j) * x (.inr j) = 0 := by
  have hflip (i) : G.Adj i (.inl false) ↔ i = .inl true := (G.adj_comm _ _).trans (hleaf i)
  have hr (i : Bool ⊕ V) :
      (G.adjMatrix ℚ *ᵥ x) i =
        G.adjMatrix ℚ i (.inl false) * x (.inl false) +
        G.adjMatrix ℚ i (.inl true) * x (.inl true) +
        ∑ j, G.adjMatrix ℚ i (.inr j) * x (.inr j) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_comm]
  have hfalse : (G.adjMatrix ℚ *ᵥ x) (.inl false) = x (.inl true) := by
    rw [hr]
    simp [SimpleGraph.adjMatrix_apply, hleaf]
  have htrue : (G.adjMatrix ℚ *ᵥ x) (.inl true) =
        x (.inl false) + ∑ j, G.adjMatrix ℚ (.inl true) (.inr j) * x (.inr j) := by
    rw [hr]
    simp only [SimpleGraph.adjMatrix_apply, hflip, G.irrefl, ↓reduceIte, one_mul,
      zero_mul, add_zero]
  have hrest (i : V) (hx : x (.inl true) = 0) :
      (G.adjMatrix ℚ *ᵥ x) (.inr i) =
        ∑ j, G.adjMatrix ℚ (.inr i) (.inr j) * x (.inr j) := by
    rw [hr, hx, mul_zero, SimpleGraph.adjMatrix_apply, if_neg (by simp [hflip])]
    simp
  constructor
  · intro h
    have hp (i) : (G.adjMatrix ℚ *ᵥ x) i = 0 := congrFun h i
    have h0 := hfalse ▸ hp (.inl false)
    refine ⟨h0, ?_, fun i => hrest i h0 ▸ hp (.inr i)⟩
    have h1 := htrue ▸ hp (.inl true)
    linarith
  · rintro ⟨h0, h1, h2⟩
    funext i
    change (G.adjMatrix ℚ *ᵥ x) i = 0
    rcases i with (_ | i)
    · rename_i a
      cases a
      · exact hfalse.trans h0
      · rw [htrue, h1, neg_add_cancel]
    · exact (hrest i h0).trans (h2 i)

theorem OMA.solution : type_of% @OMA.S_mo_253831.main := by
  refine ⟨fun _ _ G _ => leaf_equations G, ?_⟩
  intro n G
  refine ⟨SimpleGraph.isTree_starGraph _, ?_⟩
  let K := (G.adjMatrix ℚ).mulVecLin.ker
  let proj : K →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x j => x.val (.inr j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hleaf (i : Bool ⊕ Fin n) : G.Adj (.inl false) i ↔ i = .inl true := by
    cases i with
    | inl b => cases b <;> simp [G]
    | inr j => simp [G]
  have hp (x : K) := (leaf_equations G hleaf x.val).mp x.property
  have hbij : Function.Bijective proj := by
    constructor
    · intro x y he
      apply Subtype.ext
      funext i
      cases i with
      | inl b =>
        cases b
        · rw [(hp x).2.1, (hp y).2.1]
          exact congrArg Neg.neg (Finset.sum_congr rfl (fun j _ =>
            congrArg (G.adjMatrix ℚ (.inl true) (.inr j) * ·) (congrFun he j)))
        · rw [(hp x).1, (hp y).1]
      | inr j => exact congrFun he j
    · intro y
      let x : Bool ⊕ Fin n → ℚ := Sum.elim (fun b => if b then 0 else -(∑ j, y j)) y
      have hx : x ∈ K := by
        apply (leaf_equations G hleaf x).mpr
        simp [x, SimpleGraph.adjMatrix_apply, G]
      exact ⟨⟨x, hx⟩, rfl⟩
  exact (LinearEquiv.ofBijective proj hbij).finrank_eq.trans (by simp)
