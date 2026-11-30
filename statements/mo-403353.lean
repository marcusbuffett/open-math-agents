import Mathlib

/-! Source: https://mathoverflow.net/questions/403353 -/

namespace OMA.S_mo_403353

open scoped BigOperators Pointwise

abbrev Edges (r : ℕ) := Finset (Finset (Fin r))

def degree {r : ℕ} (E : Edges r) (v : Fin r) : ℕ :=
  (E.filter fun e => v ∈ e).card

def valid {r : ℕ} (n : ℕ) (E : Edges r) (w : Fin r → ℕ) : Prop :=
  (∀ v, max (degree E v) 3 ≤ w v) ∧
  (∀ e ∈ E, ∀ f ∈ E, 2 ≤ (e ∩ f).card ↔ e = f) ∧
  (∑ v, w v) - (∑ e ∈ E, (e.card - 1)) = n

abbrev Labeled (n r : ℕ) :=
  {p : Edges r × (Fin r → ℕ) // valid n p.1 p.2}

abbrev Bounded (n r : ℕ) :=
  {p : Edges r × (Fin r → Fin (2 * n + 1)) // valid n p.1 (fun v => (p.2 v).val)}

def iso {r : ℕ} (Ea Eb : Edges r) (wa wb : Fin r → ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin r), (Ea.map σ.finsetCongr.toEmbedding = Eb) ∧
    ∀ v, wa v = wb (σ v)

def classes (n r : ℕ) :=
  Quot (fun a b : Labeled n r => iso a.val.1 b.val.1 a.val.2 b.val.2)

def boundedClasses (n r : ℕ) :=
  Quot (fun a b : Bounded n r =>
    iso a.val.1 b.val.1 (fun v => (a.val.2 v).val) (fun v => (b.val.2 v).val))

/-- The unlabeled weighted hypergraphs of score n can be enumerated using at most n + n² vertices and vertex weights at most 2n. -/
theorem main : ∀ n : ℕ, Nonempty
    ((Σ r : ℕ, classes n r) ≃
      (Σ r : Fin (n + n * n + 1), boundedClasses n r.val)) ∧
  ∀ r : Fin (n + n * n + 1), Finite (boundedClasses n r.val) := by sorry

end OMA.S_mo_403353
