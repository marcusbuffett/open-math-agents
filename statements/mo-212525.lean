import Mathlib

/-!
# Can I use proximal algorithms on complex real-valued functions?

Source: https://mathoverflow.net/questions/212525
Credit: @marcusbuffett

The real coordinates contain the real and imaginary parts of each entry.
The objective and constraint set are transported together. The two
minimizations in a Douglas–Rachford step are the objective's proximal
minimization and the projection onto the constraint set.
-/

namespace OMA.S_mo_212525

abbrev CMat (n m : ℕ) := Fin n → Fin m → ℂ
abbrev RMat (n m : ℕ) := Fin n → Fin m → ℝ × ℝ

def coords (n m : ℕ) : CMat n m ≃ RMat n m where
  toFun X i j := ((X i j).re, (X i j).im)
  invFun X i j := ⟨(X i j).1, (X i j).2⟩
  left_inv X := by ext; rfl
  right_inv X := by ext <;> rfl

noncomputable def complexSq {n m : ℕ} (X Y : CMat n m) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (X i j - Y i j)

noncomputable def realSq {n m : ℕ} (X Y : RMat n m) : ℝ :=
  ∑ i, ∑ j, (((X i j).1 - (Y i j).1) ^ 2 + ((X i j).2 - (Y i j).2) ^ 2)

def Prox {E : Type} (sq : E → E → ℝ) (K : Set E) (f : E → ℝ) (x p : E) : Prop :=
  p ∈ K ∧ ∀ z ∈ K, f p + sq x p / 2 ≤ f z + sq x z / 2

def DRStep {E : Type} [AddCommGroup E] (sq : E → E → ℝ)
    (K : Set E) (f : E → ℝ) (x y : E) : Prop :=
  ∃ p q, Prox sq Set.univ f x p ∧
    Prox sq K (fun _ => 0) (p + p - x) q ∧ y = x + q - p

theorem main :
    ∀ (n m : ℕ) (K : Set (CMat n m)) (f : CMat n m → ℝ) (x y : CMat n m),
      (Prox complexSq K f x y ↔
        Prox realSq (coords n m '' K) (f ∘ (coords n m).symm) (coords n m x) (coords n m y)) ∧
      (DRStep complexSq K f x y ↔
        DRStep realSq (coords n m '' K) (f ∘ (coords n m).symm) (coords n m x) (coords n m y)) := by
  sorry

end OMA.S_mo_212525
