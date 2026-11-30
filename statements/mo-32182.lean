import Mathlib

/-!
# "Question-answer" bisimulation

Source: https://mathoverflow.net/questions/32182
Credit: @marcusbuffett

A coalgebraic formulation of question-answer bisimulation for a label relation.
The transition structure is a powerset coalgebra. On the relation of states,
a mediating coalgebra uses pairs of labels related by the question-answer
rule. Its first projection recovers all transitions, and its second
projection sends transitions to corresponding transitions. Symmetry
supplies observation in the reverse direction.
-/

namespace OMA.S_mo_32182

def labelLeft {C A : Type} (t : (C × C) × A) : C × A :=
  (t.1.1, t.2)

def labelRight {C A : Type} (t : (C × C) × A) : C × A :=
  (t.1.2, t.2)

def QuestionAnswer {C A : Type} (Q : C → C → Prop)
    (step : A → Set (C × A)) (R : Set (A × A)) : Prop :=
  (∀ x y, (x, y) ∈ R → (y, x) ∈ R) ∧
  ∀ x y, (x, y) ∈ R → ∀ a x', (a, x') ∈ step x →
    ∃ b y', Q a b ∧ (b, y') ∈ step y ∧ (x', y') ∈ R

theorem main :
    ∀ {C A : Type} (Q : C → C → Prop) (step : A → Set (C × A))
      (R : Set (A × A)),
      QuestionAnswer Q step R ↔
        (∀ x y, (x, y) ∈ R → (y, x) ∈ R) ∧
        ∃ witness : R → Set ((C × C) × R),
          ∀ r,
            (fun t => ((labelLeft t).1, (labelLeft t).2.val.1)) ''
                witness r = step r.val.1 ∧
            (fun t => ((labelRight t).1, (labelRight t).2.val.2)) ''
                witness r ⊆ step r.val.2 ∧
            ∀ t ∈ witness r, Q t.1.1 t.1.2 := by
  sorry

end OMA.S_mo_32182
