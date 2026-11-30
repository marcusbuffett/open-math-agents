import Mathlib

/-!
# Weak assassins and essential morphisms

Source: https://mathoverflow.net/questions/156040
Credit: @marcusbuffett

The class exhibited here consists of rings with a unique prime ideal
whose square is zero. The statement uses ordinary annihilators for
associated primes and minimal primes over annihilators for weak ones.
-/

namespace OMA.S_mo_156040

def ann {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : M) : Ideal R :=
  (⊥ : Submodule R M).colon {x}

def Ass {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (P : Ideal R) : Prop :=
  P.IsPrime ∧ ∃ x : M, ann x = P

def WeakAss {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (P : Ideal R) : Prop :=
  P.IsPrime ∧ ∃ x : M, ann x ≤ P ∧
    ∀ Q : Ideal R, Q.IsPrime → ann x ≤ Q → Q ≤ P → Q = P

def Essential {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) : Prop :=
  Function.Injective f ∧ ∀ L : Submodule R N, L ≠ ⊥ → L ⊓ LinearMap.range f ≠ ⊥

def SquareZeroPrime {R : Type} [CommRing R] (P : Ideal R) : Prop :=
  P.IsPrime ∧ (∀ Q : Ideal R, Q.IsPrime → Q = P) ∧ P ^ 2 = ⊥

theorem main :
    (∀ (R : Type) [CommRing R] (P : Ideal R), SquareZeroPrime P →
      (∀ (M : Type) [AddCommGroup M] [Module R M] (Q : Ideal R),
        WeakAss (M := M) Q ↔ Ass (M := M) Q) ∧
      (∀ (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        (f : M →ₗ[R] N) (Q : Ideal R), Essential f →
        (WeakAss (M := M) Q ↔ WeakAss (M := N) Q))) ∧
    (∃ (R : Type) (_ : CommRing R), ¬ IsNoetherianRing R ∧
      ∃ P : Ideal R, SquareZeroPrime P) := by
  sorry

end OMA.S_mo_156040
