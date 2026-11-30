import OMAStatements.S_mo_489732
import Mathlib

open OMA.S_mo_489732

theorem OMA.solution : type_of% @OMA.S_mo_489732.main := by
  intro p q T
  let decode (d : (n : ℕ) → Fin (digitCount p q n)) :
      (n : ℕ) → T.Level n :=
    Nat.rec T.root (fun n v => (T.child n v (d n)).1)
  let encode (a : Ray T) (n : ℕ) :=
    (T.child n (a.1 n)).symm ⟨a.1 (n + 1), a.2.2 n⟩
  have step (a : Ray T) n : (T.child n (a.1 n) (encode a n)).1 = a.1 (n + 1) :=
    congrArg Subtype.val ((T.child n (a.1 n)).apply_symm_apply _)
  let e : Ray T ≃ ((n : ℕ) → Fin (digitCount p q n)) :=
    { toFun := encode
      invFun := fun d => ⟨decode d, rfl, fun n => (T.child n (decode d n) (d n)).2⟩
      left_inv := by
        intro a
        apply Subtype.ext
        funext n
        induction n with
        | zero => exact a.2.1.symm
        | succ n ih =>
          change (T.child n (decode (encode a) n) (encode a n)).1 = a.1 (n + 1)
          change decode (encode a) n = a.1 n at ih
          rw [ih]
          exact step a n
      right_inv := by
        intro d
        funext n
        change (T.child n (decode d n)).symm
          ⟨decode d (n + 1), (T.child n (decode d n) (d n)).2⟩ = d n
        exact (T.child n (decode d n)).symm_apply_apply (d n) }
  exact ⟨e, step⟩
