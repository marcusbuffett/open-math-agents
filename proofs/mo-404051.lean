import OMAStatements.S_mo_404051
import Mathlib

open OMA.S_mo_404051

private lemma eval_append (u v : List Letter) : eval (u ++ v) = mul (eval u) (eval v) := by
  induction u with
  | nil => simp [eval, mul]
  | cons a u ih =>
    simp only [List.cons_append, eval, ih]
    unfold mul
    simp only [Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

private lemma repeat_eval (a : Letter) (n : ℕ) :
    eval (List.replicate n a) = ((n : ℤ) * (coord a).1, (n : ℤ) * (coord a).2.1, 0) := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    rw [List.replicate_succ, eval, ih]
    cases a <;> simp [coord, mul, Nat.cast_succ] <;> ring

private def horizontal (x : ℤ) :=
  List.replicate x.natAbs (if 0 ≤ x then Letter.east else Letter.west)

private def vertical (y : ℤ) :=
  List.replicate y.natAbs (if 0 ≤ y then Letter.north else Letter.south)

private lemma horizontal_eval (x : ℤ) : eval (horizontal x) = (x, 0, 0) := by
  cases x with
  | ofNat n => simp [horizontal, repeat_eval, coord]
  | negSucc n =>
    have h : ¬ 0 ≤ Int.negSucc n := by omega
    simp only [horizontal, if_neg h, repeat_eval, coord]
    change _ = _
    rw [show (Int.negSucc n).natAbs = n + 1 by rfl]
    simp [Int.negSucc_eq]

private lemma vertical_eval (y : ℤ) : eval (vertical y) = (0, y, 0) := by
  cases y with
  | ofNat n => simp [vertical, repeat_eval, coord]
  | negSucc n =>
    have h : ¬ 0 ≤ Int.negSucc n := by omega
    simp only [vertical, if_neg h, repeat_eval, coord]
    change _ = _
    rw [show (Int.negSucc n).natAbs = n + 1 by rfl]
    simp [Int.negSucc_eq]

private def rectangle (a b : ℤ) :=
  horizontal a ++ vertical b ++ horizontal (-a) ++ vertical (-b)

private lemma rectangle_eval (a b : ℤ) : eval (rectangle a b) = (0, 0, a * b) := by
  simp [rectangle, eval_append, horizontal_eval, vertical_eval, mul]

private lemma abs_eval (w : List Letter) :
    (eval w).1.natAbs + (eval w).2.1.natAbs ≤ w.length ∧
      (eval w).2.2.natAbs ≤ w.length ^ 2 := by
  induction w with
  | nil => simp [eval]
  | cons a w ih =>
    rcases ih with ⟨hp, hz⟩
    have hdir : (coord a).1.natAbs + (coord a).2.1.natAbs = 1 := by cases a <;> decide
    have hcoord : (coord a).2.2 = 0 := by cases a <;> rfl
    simp only [eval, mul, List.length_cons, hcoord, zero_add]
    have hx := Int.natAbs_add_le (coord a).1 (eval w).1
    have hy := Int.natAbs_add_le (coord a).2.1 (eval w).2.1
    have hz' := Int.natAbs_add_le (eval w).2.2 ((coord a).1 * (eval w).2.1)
    rw [Int.natAbs_mul] at hz'
    have hm : (coord a).1.natAbs * (eval w).2.1.natAbs ≤ w.length :=
      calc
        _ ≤ 1 * (eval w).2.1.natAbs := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by omega
    constructor
    · omega
    · calc
        _ ≤ w.length ^ 2 + w.length := hz'.trans (Nat.add_le_add hz hm)
        _ ≤ (w.length + 1) ^ 2 := by nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_404051.main := by
  intro x y z
  constructor
  · intro w h
    simpa [h] using abs_eval w
  · let n := z.natAbs
    let m := Nat.sqrt n + 1
    let q := n / m
    let r := n % m
    let s : ℤ := if 0 ≤ z then 1 else -1
    have hd : q * m + r = n := by dsimp [q, r]; rw [Nat.mul_comm, Nat.div_add_mod]
    have hm : 0 < m := Nat.zero_lt_succ _
    have hr : r < m := Nat.mod_lt _ hm
    have hq : q < m := (Nat.div_lt_iff_lt_mul hm).2 (Nat.lt_succ_sqrt n)
    have hsg : s.natAbs = 1 := by dsimp [s]; split <;> decide
    have hsign : s * (n : ℤ) = z := by
      dsimp [n, s]
      split_ifs with hz
      · simp [Int.natAbs_of_nonneg hz]
      · have ha := Int.natAbs_of_nonneg (a := -z) (by omega)
        rw [Int.natAbs_neg] at ha
        omega
    have hdc : (q : ℤ) * m + r = n := by exact_mod_cast hd
    refine ⟨vertical y ++ horizontal x ++ rectangle m (s * q) ++ rectangle r s, ?_, ?_⟩
    · simp only [eval_append, horizontal_eval, vertical_eval, rectangle_eval, mul,
        zero_add, add_zero, mul_zero, Prod.mk.injEq, true_and]
      calc
        _ = s * ((q : ℤ) * m + r) := by ring
        _ = z := hdc ▸ hsign
    · simp [rectangle, vertical, horizontal, Int.natAbs_mul, hsg]
      change _ ≤ x.natAbs + y.natAbs + 8 * m
      omega
