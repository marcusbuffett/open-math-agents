import Mathlib

/-!
# Is there an abstract logic satisfying the Löwenhein-Skolem property for single sentences but not for countable sets of sentences?

Source: https://mathoverflow.net/questions/472761
Credit: @marcusbuffett

Extend first-order logic on the language of countably many unary predicates
by sentences indexed by n. The n-th added sentence holds if the domain is
uncountable, or the last nonempty predicate exists and has index at least n.
Allow arbitrary finite Boolean combinations of the first-order and added
sentences. Single sentences have countable models whenever satisfiable,
but the countable theory of all added sentences has only uncountable models.
-/

open FirstOrder

namespace OMA.S_mo_472761

inductive Pred : ℕ → Type
  | unary (i : ℕ) : Pred 1

abbrev L : Language := ⟨fun _ => Empty, Pred⟩

abbrev interpretation {M : Type} (P : ℕ → Set M) : L.Structure M where
  funMap f := Empty.elim f
  RelMap
    | .unary i => fun x => x 0 ∈ P i

inductive Sentence
  | firstOrder (φ : L.Sentence)
  | cutoff (n : ℕ)
  | neg (φ : Sentence)
  | conj (φ ψ : Sentence)

def holds {M : Type} (P : ℕ → Set M) : Sentence → Prop
  | .firstOrder φ => @Language.Sentence.Realize L M (interpretation P) φ
  | .cutoff n => ¬ Countable M ∨ ∃ k ≥ n, (P k).Nonempty ∧ ∀ i > k, P i = ∅
  | .neg φ => ¬ holds P φ
  | .conj φ ψ => holds P φ ∧ holds P ψ

theorem main :
    (∀ φ : Sentence, (∃ (M : Type) (_ : Nonempty M) (P : ℕ → Set M), holds P φ) →
      ∃ (N : Type) (_ : Nonempty N) (_ : Countable N) (Q : ℕ → Set N), holds Q φ) ∧
    (∃ (M : Type) (_ : Nonempty M) (P : ℕ → Set M), ∀ n, holds P (.cutoff n)) ∧
    ¬ (∃ (M : Type) (_ : Nonempty M) (_ : Countable M) (P : ℕ → Set M),
      ∀ n, holds P (.cutoff n)) := by
  sorry

end OMA.S_mo_472761
