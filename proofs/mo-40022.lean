import OMAStatements.S_mo_40022

open OMA.S_mo_40022

private theorem zero_unique {n : ℕ} {s t : Tables n} (hs : IsDioid s) (ht : IsDioid t)
    (h : s.add = t.add) : s.zero = t.zero := by
  have h₁ := (hs.2.2.1 t.zero).1
  have h₂ := (ht.2.2.1 s.zero).1
  rw [h, ht.2.1] at h₁
  exact h₂.symm.trans h₁

private theorem tables_eq {n : ℕ} {s t : Tables n} (hs : IsDioid s) (ht : IsDioid t)
    (ha : s.add = t.add) (hm : s.mul = t.mul) (h₁ : s.one = t.one) : s = t := by
  have hz := zero_unique hs ht ha
  cases s
  cases t
  cases ha
  cases hm
  cases hz
  cases h₁
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_40022.main := by
  classical
  intro n
  constructor
  · let enc : {t : Tables n // IsDioid t} →
        (Fin n × Fin n → Fin n) × (Fin n × Fin n → Fin n) × Fin n :=
      fun t => (t.val.add, t.val.mul, t.val.one)
    have henc : Function.Injective enc := by
      intro s t h
      exact Subtype.ext (tables_eq s.property t.property
        (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h)
        (congrArg (Prod.snd ∘ Prod.snd) h))
    simpa [Nat.card_eq_fintype_card, pow_two, mul_assoc] using
      Nat.card_le_card_of_injective enc henc
  · let enc : {t : Tables n // IsDioid t ∧ IsMaxAddition t} →
        (Equiv.Perm (Fin n) × (Fin n × Fin n → Fin n)) × Fin n :=
      fun t => ((Classical.choose t.property.2, t.val.mul), t.val.one)
    have henc : Function.Injective enc := by
      intro s t h
      have he := congrArg (Prod.fst ∘ Prod.fst) h
      change Classical.choose s.property.2 = Classical.choose t.property.2 at he
      have ha : s.val.add = t.val.add := by
        funext p
        rcases p with ⟨x, y⟩
        rw [Classical.choose_spec s.property.2 x y, Classical.choose_spec t.property.2 x y, he]
      exact Subtype.ext (tables_eq s.property.1 t.property.1 ha
        (congrArg (Prod.snd ∘ Prod.fst) h) (congrArg Prod.snd h))
    simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using
      Nat.card_le_card_of_injective enc henc
