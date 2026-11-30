import Mathlib

/-!
# Regularity of solution of nonlinear equation

Source: https://mathoverflow.net/questions/133655
Credit: @marcusbuffett

The regularity implication fails for the biharmonic operator in two
dimensions. The smooth nonlinear term uses just the first coordinate's
fourth derivative. The strict inequality holds for the full Hölder norm,
including both the supremum norm and the seminorm.
-/

namespace OMA.S_mo_133655

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def partialFour (u : Plane → ℝ) (v : Fin 4 → Fin 2) (x : Plane) : ℝ :=
  iteratedFDeriv ℝ 4 u x (fun i => PiLp.single 2 (v i) 1)

noncomputable def biharmonic (u : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, partialFour u ![i, i, j, j] x

def HolderBound (a : ℝ) (s : Set Plane) (f : Plane → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ C * dist x y ^ a

noncomputable def supNorm (s : Set Plane) (f : Plane → ℝ) : ℝ :=
  sSup {v | ∃ x ∈ s, v = |f x|}

noncomputable def seminorm (a : ℝ) (s : Set Plane) (f : Plane → ℝ) : ℝ :=
  sSup {v | ∃ x ∈ s, ∃ y ∈ s, v = |f x - f y| / dist x y ^ a}

noncomputable def holderNorm (a : ℝ) (s : Set Plane) (f : Plane → ℝ) : ℝ :=
  supNorm s f + seminorm a s f

theorem main :
    ∃ u : Plane → ℝ,
      ContDiff ℝ 4 u ∧
      (∀ v, HolderBound (1 / 2) (Metric.ball 0 1) (partialFour u v)) ∧
      (∀ x : Plane, biharmonic u x + (1 - partialFour u (fun _ => 0) x) = 1) ∧
      holderNorm (1 / 2) (Metric.ball 0 1) (fun x => 1 - partialFour u (fun _ => 0) x) <
        holderNorm (1 / 2) (Metric.ball 0 1) (biharmonic u) ∧
      ¬ HolderBound (3 / 4) (Metric.ball 0 (1 / 2)) (partialFour u (fun _ => 0)) := by
  sorry

end OMA.S_mo_133655
