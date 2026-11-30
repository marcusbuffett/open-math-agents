import OMAStatements.S_mo_417221
import Mathlib

open DyckStep List OMA.S_mo_417221

private theorem insertable (a b : List DyckStep) (w : DyckWord) :
    (∃ v : DyckWord, v.toList = a ++ w.toList ++ b) ↔
      (∃ v : DyckWord, v.toList = a ++ b) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨⟨a ++ b, ?_, fun i ↦ ?_⟩, rfl⟩
    · have he := v.count_U_eq_count_D
      rw [hv] at he
      simp only [count_append, w.count_U_eq_count_D] at he ⊢
      omega
    · by_cases hi : i ≤ a.length
      · have hp := v.count_D_le_count_U i
        rw [hv, append_assoc, take_append_of_le_length hi] at hp
        rwa [take_append_of_le_length hi]
      · have hp := v.count_D_le_count_U (i + w.toList.length)
        rw [hv, append_assoc] at hp
        simp only [take_append, count_append] at hp ⊢
        have ha : a.length ≤ i + w.toList.length := by omega
        have he : i + w.toList.length - a.length - w.toList.length = i - a.length := by omega
        have hw : w.toList.length ≤ i + w.toList.length - a.length := by omega
        rw [take_of_length_le ha, take_of_length_le hw, he, w.count_U_eq_count_D] at hp
        rw [take_of_length_le (Nat.le_of_lt (Nat.lt_of_not_ge hi))]
        omega
  · rintro ⟨v, hv⟩
    refine ⟨⟨a ++ w.toList ++ b, ?_, fun i ↦ ?_⟩, rfl⟩
    · have he := v.count_U_eq_count_D
      rw [hv] at he
      simp only [count_append, w.count_U_eq_count_D] at he ⊢
      omega
    · rw [append_assoc]
      by_cases hi : i ≤ a.length
      · have hp := v.count_D_le_count_U i
        rw [hv, take_append_of_le_length hi] at hp
        rwa [take_append_of_le_length hi]
      · have ha : a.length ≤ i := by omega
        simp only [take_append, count_append]
        rw [take_of_length_le ha]
        by_cases hw : i - a.length ≤ w.toList.length
        · have hp := v.count_D_le_count_U a.length
          rw [hv, take_append_of_le_length le_rfl, take_length] at hp
          have hh := w.count_D_le_count_U (i - a.length)
          rw [show i - a.length - w.toList.length = 0 by omega, take_zero]
          simp only [count_nil, add_zero]
          omega
        · have hz : w.toList.length ≤ i - a.length := by omega
          have hp := v.count_D_le_count_U (i - w.toList.length)
          rw [hv, take_append, count_append, count_append,
            take_of_length_le (show a.length ≤ i - w.toList.length by omega)] at hp
          rw [show i - w.toList.length - a.length = i - a.length - w.toList.length by omega] at hp
          rw [take_of_length_le hz, w.count_U_eq_count_D]
          omega

private noncomputable def chordEquiv (n m : ℕ) :
    Marked n m ≃ (Fin (2 * n + 1) × {v : DyckWord // v.semilength = n}) ×
      {v : DyckWord // v.semilength = m} where
  toFun q :=
    let v := Classical.choose ((insertable q.before q.after q.inside.val.nest).1 q.valid)
    have hv : v.toList = q.before ++ q.after :=
      Classical.choose_spec ((insertable q.before q.after q.inside.val.nest).1 q.valid)
    ((⟨q.before.length, by have := q.length_outside; omega⟩,
      ⟨v, by
        have hlen := v.two_mul_semilength_eq_length
        rw [hv, length_append, q.length_outside] at hlen
        omega⟩), q.inside)
  invFun p :=
    let i := p.1.1
    let v := p.1.2.val
    let a := v.toList.take i
    let b := v.toList.drop i
    ⟨a, p.2, b,
      (insertable a b p.2.val.nest).2 ⟨v, (take_append_drop i v.toList).symm⟩, by
        rw [← length_append, take_append_drop, ← v.two_mul_semilength_eq_length, p.1.2.property]⟩
  left_inv := by
    intro q
    have hv := Classical.choose_spec ((insertable q.before q.after q.inside.val.nest).1 q.valid)
    cases q
    simp only [hv, take_append_of_le_length le_rfl, take_length, drop_append_of_le_length le_rfl,
      drop_length, nil_append]
  right_inv := by
    rintro ⟨⟨i, v⟩, w⟩
    have hlen := v.val.two_mul_semilength_eq_length
    rw [v.property] at hlen
    have hi : i.val ≤ v.val.toList.length := by have := i.isLt; omega
    have hv := Classical.choose_spec ((insertable (v.val.toList.take i) (v.val.toList.drop i)
      w.val.nest).1 ((insertable (v.val.toList.take i) (v.val.toList.drop i) w.val.nest).2
        ⟨v.val, (take_append_drop i v.val.toList).symm⟩))
    apply Prod.ext
    · apply Prod.ext
      · exact Fin.ext (by simp [length_take, min_eq_left hi])
      · exact Subtype.ext (DyckWord.ext (hv.trans (take_append_drop i v.val.toList)))
    · rfl

theorem OMA.solution : type_of% @OMA.S_mo_417221.main := by
  intro n m
  rw [Nat.card_congr (chordEquiv n m), Nat.card_eq_fintype_card]
  simp [DyckWord.card_dyckWord_semilength_eq_catalan]
