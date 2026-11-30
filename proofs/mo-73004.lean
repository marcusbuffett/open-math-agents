import OMAStatements.S_mo_73004

open OMA.S_mo_73004
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_73004.main := by
  classical
  constructor
  · intro n hn perms
    let f (s : Fin n → Bool) : ℝ := if ∀ i, s i = false then 0 else 1
    let g (s : Fin n → Bool) : ℝ := ∑ i, if s i then 1 else 0
    let j : Fin n := ⟨0, by omega⟩
    let s (i : Fin n) : Bool := decide (i = j)
    let t (_ : Fin n) : Bool := true
    refine ⟨f, g, ?_, ?_, s, t, ?_, ?_⟩
    · intro p _ u
      have h : (∀ i, u (p i) = false) ↔ ∀ i, u i = false := by
        constructor
        · intro h i
          simpa using h (p.symm i)
        · exact fun h i => h (p i)
      simp [f, Function.comp_def, h]
    · intro p _ u
      simpa [g, Function.comp_def] using
        Equiv.sum_comp p (fun i => if u i then (1 : ℝ) else 0)
    · have hs : ¬ ∀ i, s i = false := fun h => by simpa [s] using h j
      have ht : ¬ ∀ i, t i = false := fun h => by simpa [t] using h j
      change (if (∀ i, s i = false) then (0 : ℝ) else 1) =
        (if (∀ i, t i = false) then 0 else 1)
      rw [if_neg hs, if_neg ht]
    · have hs : g s = 1 := by
        dsimp [g]
        rw [Finset.sum_eq_single j]
        · simp [s]
        · intro i _ hi
          simp [s, hi]
        · simp
      have ht : g t = n := by simp [g, t]
      rw [hs, ht]
      exact ne_of_lt (by exact_mod_cast (show 1 < n by omega))
  · intro n
    let e := Fintype.equivFin (Fin n → Bool)
    let f (s : Fin n → Bool) : ℝ := (e s).val
    have hf : Function.Injective f := fun a b h =>
      e.injective (Fin.val_injective (Nat.cast_injective h))
    refine ⟨f, ?_, fun reps h => ?_⟩
    · intro p hp s
      have h1 : p = 1 := hp
      subst p
      rfl
    · have hu : reps = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro s
        obtain ⟨t, ht, hts⟩ := h s
        rwa [hf hts] at ht
      rw [hu, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
