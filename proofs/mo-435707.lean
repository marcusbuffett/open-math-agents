import OMAStatements.S_mo_435707

open OMA.S_mo_435707
open scoped BigOperators

open Quiver

private theorem criterion (V : Type*) [Finite V] [Quiver V]
    [∀ a b : V, Subsingleton (a ⟶ b)] :
    FiniteDimensional ℂ (PathSpace V) ↔ ∀ (a : V) (p : Path a a), p.length = 0 := by
  classical
  constructor
  · intro h a p
    let : Finite (Σ x y : V, Path x y) :=
      (Finsupp.basisSingleOne : Module.Basis (Σ x y : V, Path x y) ℂ (PathSpace V)).linearIndependent.finite
    let q : ℕ → Path a a := Nat.rec .nil fun _ r => r.comp p
    have hq (n : ℕ) : (q n).length = n * p.length := by
      induction n with
      | zero => simp [q]
      | succ n ih =>
        change ((q n).comp p).length = (n + 1) * p.length
        rw [Path.length_comp, ih, Nat.succ_mul]
    by_contra hp
    have hi : Function.Injective q := by
      intro m n he
      have hl : m * p.length = n * p.length := by
        rw [← hq, ← hq, he]
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp) hl
    have : Finite (Path a a) := Finite.of_injective (fun r : Path a a =>
      (⟨a, a, r⟩ : Σ x y : V, Path x y)) (by
        intro x y hxy
        cases hxy
        rfl)
    have : Finite ℕ := Finite.of_injective q hi
    exact not_finite ℕ
  · intro h
    let := Fintype.ofFinite V
    let r (x y : V) := ∃ p : Path y x, p.length ≠ 0
    have rt : IsTrans V r := ⟨by
      intro a b c
      rintro ⟨p, hp⟩ ⟨q, hq⟩
      exact ⟨q.comp p, by rw [Path.length_comp]; omega⟩⟩
    have ri : Std.Irrefl r := ⟨fun a ⟨p, hp⟩ => hp (h a p)⟩
    have hlen {a b : V} (p : Path a b) : p.toList.length = p.length := by
      induction p with
      | nil => rfl
      | cons p f ih => simp [ih]
    have hbound {a b : V} (p : Path a b) : p.toList.length ≤ Fintype.card V := by
      have chain : p.toList.IsChain r := p.isChain_toList_nonempty.imp (by
        rintro x y ⟨e⟩
        exact ⟨e.toPath, by simp⟩)
      have nd : p.toList.Nodup := chain.pairwise.nodup
      simpa [List.toFinset_card_of_nodup nd] using
        (Finset.card_le_univ (s := p.toList.toFinset))
    have : Finite {l : List V | l.length ≤ Fintype.card V} :=
      (List.finite_length_le V _).to_subtype
    have paths (a b : V) : Finite (Path a b) :=
      Finite.of_injective (fun p : Path a b =>
        (⟨p.toList, hbound p⟩ : {l : List V | l.length ≤ Fintype.card V}))
        (fun p q e => (Path.toList_injective _ _) (congrArg Subtype.val e))
    exact Module.Finite.of_basis Finsupp.basisSingleOne

theorem OMA.solution : type_of% @OMA.S_mo_435707.main := by
  refine ⟨criterion, ?_, ?_, ?_⟩
  · intro x y
    change (Nonempty (PLift (x + 1 = y)) ∨ Nonempty (PLift (y + 1 = x))) ↔
      (Nonempty (PLift (x < y ∧ (x + 1 = y ∨ y + 1 = x))) ∨
        Nonempty (PLift (y < x ∧ (y + 1 = x ∨ x + 1 = y))))
    simp only [nonempty_plift, nonempty_prop]
    fin_cases x <;> fin_cases y <;> decide
  · let := cyclicSquare
    let : ∀ a b : Fin 4, Subsingleton (a ⟶ b) := fun _ _ => inferInstanceAs (Subsingleton (PLift _))
    intro h
    let p : Quiver.Path (0 : Fin 4) 0 :=
            let e (x : Fin 4) : cyclicSquare.Hom x (x + 1) := PLift.up rfl
      (((((Quiver.Path.nil : Quiver.Path (0 : Fin 4) 0).cons (e 0)).cons
        (e 1)).cons (e 2)).cons (e 3))
    have he := (criterion (Fin 4)).mp h 0 p
    simp [p] at he
  · let := orderedSquare
    let : ∀ a b : Fin 4, Subsingleton (a ⟶ b) := fun _ _ => inferInstanceAs (Subsingleton (PLift _))
    apply (criterion (Fin 4)).mpr
    have aux {a b : Fin 4} (p : Quiver.Path a b) : p.length + a.val ≤ b.val := by
      induction p with
      | nil => simp
      | cons p e ih =>
        have he := e.down.1
        simp only [Path.length_cons]
        omega
    intro a p
    have := aux p
    omega
