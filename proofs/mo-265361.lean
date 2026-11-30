import OMAStatements.S_mo_265361
import Mathlib

open NormedSpace Set

theorem OMA.solution : type_of% @OMA.S_mo_265361.main := by
  intro A _ _ _ eval z hReflexive
  let S := Submodule.span ℂ (range (eval ∘ z))
  let T := S.topologicalClosure
  apply Set.Subset.antisymm
  · intro φ hφ a ha
    let C := inclusionInDoubleDual ℂ A a
    have hs : S ≤ LinearMap.ker C.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n, rfl⟩
      exact LinearMap.mem_ker.mpr (ha n)
    have hc : IsClosed (LinearMap.ker C.toLinearMap : Set (StrongDual ℂ A)) :=
      isClosed_eq C.continuous continuous_const
    exact LinearMap.mem_ker.mp (S.topologicalClosure_minimal hs hc hφ)
  · intro φ hφ
    by_contra h
    change φ ∉ T at h
    obtain ⟨ℓ, c, hbelow, habove⟩ :=
      RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
        (T.restrictScalars ℝ).convex S.isClosed_topologicalClosure h
    have hc : 0 < c := by
      simpa using hbelow 0 T.zero_mem
    have hvanish (ψ : StrongDual ℂ A) (hψ : ψ ∈ T) : ℓ ψ = 0 := by
      by_contra hn
      let w : ℂ := (c : ℂ) / ℓ ψ
      have hbound := hbelow (w • ψ) (T.smul_mem w hψ)
      have he : ℓ (w • ψ) = (c : ℂ) := by
        rw [map_smul]
        change (c : ℂ) / ℓ ψ * ℓ ψ = (c : ℂ)
        exact div_mul_cancel₀ _ hn
      simp [he] at hbound
    obtain ⟨a, ha⟩ := hReflexive ℓ
    have he (ψ : StrongDual ℂ A) : ψ a = ℓ ψ :=
      congrArg (fun f : StrongDual ℂ (StrongDual ℂ A) ↦ f ψ) ha
    have hz (n : ℕ) : eval (z n) a = 0 := by
      rw [he]
      exact hvanish _ (S.le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩))
    have hf : ℓ φ = 0 := (he φ).symm.trans (hφ a hz)
    have : c < 0 := by simpa [hf] using habove
    exact (lt_asymm hc this)
