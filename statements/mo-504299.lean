import Mathlib

/-!
# Sampling irredundant generating families for $S_n$

Source: https://mathoverflow.net/questions/504299
Credit: @marcusbuffett
-/

namespace OMA.S_mo_504299

open scoped BigOperators

abbrev Permutation (n : ℕ) := Equiv.Perm (Fin n)

def irredundant {n : ℕ} (s : Finset (Permutation n)) : Prop :=
  Subgroup.closure (s : Set (Permutation n)) = ⊤ ∧
    ∀ g ∈ s, Subgroup.closure (↑(s.erase g) : Set (Permutation n)) ≠ ⊤

def closureStep {n : ℕ} (s : Finset (Permutation n)) : Finset (Permutation n) :=
  s ∪ s.image (·⁻¹) ∪ (s ×ˢ s).image (fun xy => xy.1 * xy.2)

def closureTable {n : ℕ} (s : Finset (Permutation n)) (k : ℕ) : Finset (Permutation n) :=
  match k with
  | 0 => insert 1 s
  | k + 1 => closureStep (closureTable s k)

def generates {n : ℕ} (s : Finset (Permutation n)) : Bool :=
  decide (closureTable s (Fintype.card (Permutation n)) = Finset.univ)

def candidates (n k : ℕ) : Finset (Finset (Permutation n)) :=
  ((Finset.univ : Finset (Permutation n)).powersetCard k).filter fun s =>
    generates s = true ∧ ∀ g ∈ s, generates (s.erase g) = false

private def permEmbedding (n : ℕ) : Permutation n ↪ (Fin n → Fin n) :=
  ⟨fun g => g, fun _ _ h => Equiv.ext fun x => congrFun h x⟩

private def code {n : ℕ} (s : Finset (Permutation n)) : ℕ :=
  Encodable.encode (s.map (permEmbedding n))

def ticketLE {n : ℕ} (s t : Finset (Permutation n)) : Prop :=
  code s ≤ code t

instance {n : ℕ} : DecidableRel (ticketLE (n := n)) :=
  fun s t => inferInstanceAs (Decidable (code s ≤ code t))

instance {n : ℕ} : IsTrans _ (ticketLE (n := n)) :=
  ⟨fun _ _ _ => le_trans⟩

instance {n : ℕ} : Std.Antisymm (ticketLE (n := n)) :=
  ⟨fun _ _ h₁ h₂ => Finset.map_injective (permEmbedding n)
    (Encodable.encode_injective (le_antisymm h₁ h₂ : _))⟩

instance {n : ℕ} : Std.Total (ticketLE (n := n)) :=
  ⟨fun s t => le_total (code s) (code t)⟩

def tickets (n k : ℕ) : List (Finset (Permutation n)) :=
  (candidates n k).sort ticketLE

/-- A finite ticket table. Choosing a uniform ticket gives an exact uniform draw. -/
theorem main : ∀ (n k : ℕ),
    (tickets n k).Nodup ∧
      ∀ s, s ∈ tickets n k ↔ s.card = k ∧ irredundant s := by
  sorry

end OMA.S_mo_504299
