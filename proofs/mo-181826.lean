import OMAStatements.S_mo_181826
import Mathlib

open OMA.S_mo_181826

private theorem parityAppend {α : Type*} [DecidableEq α] (a : α) (x y : List α) :
    parity a (x ++ y) = parity a x + parity a y := by
  simp [parity, List.count_append]

private theorem parityCons {α : Type*} [DecidableEq α] (a x : α) (w : List α) :
    parity a (x :: w) = (if x = a then 1 else 0) + parity a w := by
  by_cases h : x = a <;> simp [parity, h, add_comm]

private theorem parityNil {α : Type*} [DecidableEq α] (a : α) :
    parity a [] = 0 := rfl

private theorem twoZero : (1 : ZMod 2) + 1 = 0 := by decide

private theorem crossingAppend {α : Type*} [DecidableEq α] (a b : α) (x y : List α) :
    crossing a b (x ++ y) =
      crossing a b x + crossing a b y + parity b x * parity a y := by
  induction x with
  | nil => simp [crossing, parity]
  | cons z zs ih =>
    by_cases h : z = b
    · subst z
      simp only [List.cons_append, crossing, if_true, parityAppend, ih]
      rw [parityCons, if_pos rfl]
      ring
    · simp [List.cons_append, crossing, h, ih, parityCons]

private theorem evenPair {α : Type*} [DecidableEq α] (a x : α) :
    parity a [x, x] = 0 := by
  by_cases h : x = a <;> simp [parityCons, parityNil, h, twoZero]

theorem OMA.solution : type_of% @OMA.S_mo_181826.main := by
  intro n edges
  induction edges using Finset.induction_on with
  | empty =>
    intro _
    let w := (List.finRange n).flatMap (fun a ↦ [a, a])
    refine ⟨w, ?_, ?_⟩
    · intro a
      refine ⟨List.mem_flatMap.mpr ⟨a, by simp, by simp⟩, ?_⟩
      have h (xs : List (Fin n)) : parity a (xs.flatMap (fun x ↦ [x, x])) = 0 := by
        induction xs with
        | nil => simp [parity]
        | cons x xs ih => rw [List.flatMap_cons, parityAppend, evenPair, ih, add_zero]
      exact h _
    · intro a b hab
      have h (xs : List (Fin n)) : crossing a b (xs.flatMap (fun x ↦ [x, x])) = 0 := by
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [List.flatMap_cons, crossingAppend, evenPair, zero_mul, add_zero, ih, add_zero]
          by_cases hx : x = b
          · subst x
            simp [crossing, parityCons, parityNil, hab.ne.symm]
          · simp [crossing, hx]
      simpa using h (List.finRange n)
  | @insert e rest he ih =>
    intro h
    have horder := h e (Finset.mem_insert_self e rest)
    obtain ⟨w, hw, hcross⟩ := ih (fun p hp ↦ h p (Finset.mem_insert_of_mem hp))
    let v := [e.1, e.2, e.1, e.2]
    have hv (a : Fin n) : parity a v = 0 := by
      by_cases h₁ : e.1 = a <;> by_cases h₂ : e.2 = a <;>
        simp [v, parityCons, parityNil, h₁, h₂, twoZero]
    refine ⟨v ++ w, fun a ↦ ⟨List.mem_append_right _ (hw a).1, by
      rw [parityAppend, hv, (hw a).2, add_zero]⟩, ?_⟩
    intro a b hab
    rw [crossingAppend, hv, zero_mul, add_zero, hcross a b hab]
    have hlocal : crossing a b v = if (a, b) = e then 1 else 0 := by
      obtain ⟨x, y⟩ := e
      change x < y at horder
      change crossing a b [x, y, x, y] = if (a, b) = (x, y) then 1 else 0
      by_cases ha : a = x
      · subst a
        by_cases hb : b = y
        · subst b
          simp [crossing, parityCons, parityNil, horder.ne, horder.ne.symm]
        · simp [crossing, hab.ne, hb, Ne.symm hb, Prod.mk.injEq]
      · by_cases hay : a = y
        · subst a
          have hxb : x ≠ b := (horder.trans hab).ne
          simp [crossing, hxb, hab.ne, ha, Prod.mk.injEq]
        · simp [crossing, parityCons, parityNil, ha, Ne.symm ha, Ne.symm hay, Prod.mk.injEq]
    rw [hlocal]
    by_cases hp : (a, b) = e
    · subst e
      simp [he]
    · simp [Finset.mem_insert, hp]
