import OMAStatements.S_mo_179214

open OMA.S_mo_179214
open scoped BigOperators

open Topology

private theorem weakHausdorff {K E F : Type} [Field K] [TopologicalSpace K] [T2Space K]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (B : E →ₗ[K] F →ₗ[K] K) :
    T2Space (WeakBilin B) ↔ Function.Injective B := by
  refine ⟨fun h => ?_, fun h => (WeakBilin.isEmbedding h).t2Space⟩
  have : T2Space (WeakBilin B) := h
  have hind : IsInducing (fun (x : WeakBilin B) y => B x y) := ⟨rfl⟩
  intro x y hxy
  exact hind.injective (congrArg (fun f : F →ₗ[K] K => (f : F → K)) hxy)

theorem OMA.solution : type_of% @OMA.S_mo_179214.main := by
  classical
  intro K E F _ _ _ _ _ B
  dsimp only
  have hsep : ∀ {A C : Type} (zero : A) (P : A → C → Prop),
      (∀ x, x ≠ zero → ∃ y, ¬P x y) ↔ ∀ x, (∀ y, P x y) → x = zero := by
    intro A C zero P
    constructor
    · intro h x hx
      by_contra hn
      obtain ⟨y, hy⟩ := h x hn
      exact hy (hx y)
    · intro h x hx
      by_contra hn
      push Not at hn
      exact hx (h x hn)
  have hnon : (_ ∧ _) ↔ B.Nondegenerate :=
    and_congr (hsep 0 (fun x y => B x y = 0)) (hsep 0 (fun y x => B x y = 0))
  refine ⟨hnon, ?_⟩
  intro _ _
  rw [hnon, weakHausdorff, weakHausdorff, LinearMap.Nondegenerate,
    ← LinearMap.flip_separatingLeft (B := B), LinearMap.separatingLeft_iff_ker_eq_bot,
    LinearMap.separatingLeft_iff_ker_eq_bot, LinearMap.ker_eq_bot, LinearMap.ker_eq_bot]
