import Mathlib

/-!
# Realizing degree-two codes by boxes

R. Amzi Jeffs, Henry Siegel, David Staudinger, and Yiqing Wang,
*Embedding dimension gaps in sparse codes*, Theorem 2.
https://arxiv.org/abs/2309.14862

A bounded code contains the empty codeword. In the degree-two
condition, each excluded word violates a unary exclusion, an
incompatibility of two neurons, or an inclusion implication.
A repeated index in the incompatibility clause expresses a unary
exclusion. We prove the stated dimension bound for closed
axis-parallel boxes, including codes with identical neurons and
codes on fewer than two neurons.
-/

namespace OMA.S_arxiv_2309_14862

def Satisfies {I : Type} (requires forbids : I → I → Prop) (S : I → Bool) : Prop :=
  (∀ i j, requires i j → S i = true → S j = true) ∧
    (∀ i j, forbids i j → S i = true → S j = true → False)

def DegreeTwo {I : Type} (C : (I → Bool) → Prop) : Prop :=
  C (fun _ => false) ∧ ∀ S, ¬ C S →
    (∃ i j, S i = true ∧ S j = false ∧
      ∀ T, C T → T i = true → T j = true) ∨
    (∃ i j, S i = true ∧ S j = true ∧
      ∀ T, C T → T i = true → T j = true → False)

theorem main : ∀ m : ℕ, ∀ C : (Fin m → Bool) → Prop, DegreeTwo C →
    ∃ lo hi : Fin m → Fin (max 1 (m-1)) → ℝ,
      ∀ S : Fin m → Bool, C S ↔
        ∃ x : Fin (max 1 (m-1)) → ℝ, ∀ i,
          S i = true ↔ ∀ k, x k ∈ Set.Icc (lo i k) (hi i k) := by
  sorry

end OMA.S_arxiv_2309_14862
