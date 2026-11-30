import OMAStatements.S_mo_202553
import Mathlib

open OMA.S_mo_202553
open Ideal

private theorem px : Prime x := MvPolynomial.X_prime

private theorem py : Prime y := MvPolynomial.X_prime

private theorem x_not_y : ¬ x ∣ y := by
  rw [x, y, MvPolynomial.X_dvd_X]
  decide

private theorem y_not_x : ¬ y ∣ x := by
  rw [x, y, MvPolynomial.X_dvd_X]
  decide

private theorem not_dvd_power {q a : R} (hq : Prime q) (hna : ¬ q ∣ a) (n : ℕ) :
    ¬ q ∣ a ^ n := fun h => hna (hq.dvd_of_dvd_pow h)

private theorem included (I : Ideal R) : (I : Set R) ⊆ fromOpen I := by
  intro f hf
  exact ⟨⟨0, by simpa using hf⟩, ⟨0, by simpa using hf⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_202553.main := by
  dsimp only
  let H₁ : Ideal R := span {x ^ 2}
  let H₂ : Ideal R := span {x * y}
  let Y : Ideal R := span {x}
  let D : Ideal R := span {x, y}
  have h₁ : H₁ ≤ Y := span_singleton_le_span_singleton.mpr (dvd_pow_self _ (by decide))
  have h₂ : H₂ ≤ Y := span_singleton_le_span_singleton.mpr (dvd_mul_right _ _)
  have hD : Y ≤ D := span_le.mpr (by
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    exact subset_span (by simp))
  refine ⟨?_, ?_, ?_, ?_, sup_eq_right.mpr hD,
    sup_eq_right.mpr (h₁.trans hD), sup_eq_right.mpr (h₂.trans hD)⟩
  · apply Set.Subset.antisymm _ (included H₁)
    rintro f ⟨_, n, hn⟩
    exact mem_span_singleton.mpr
      (px.pow_dvd_of_dvd_mul_left 2 (not_dvd_power px x_not_y n) (mem_span_singleton.mp hn))
  · apply Set.Subset.antisymm _ (included H₂)
    rintro f ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    have hyf : y ∣ f :=
      (py.dvd_or_dvd ((dvd_mul_left y x).trans (mem_span_singleton.mp hm))).resolve_left
        (not_dvd_power py y_not_x m)
    have hxf : x ∣ f :=
      (px.dvd_or_dvd ((dvd_mul_right x y).trans (mem_span_singleton.mp hn))).resolve_left
        (not_dvd_power px x_not_y n)
    obtain ⟨g, rfl⟩ := hxf
    obtain ⟨z, rfl⟩ := (py.dvd_or_dvd hyf).resolve_left y_not_x
    exact mem_span_singleton.mpr ⟨z, by ring⟩
  · apply Set.Subset.antisymm
    · rintro f ⟨_, n, hn⟩
      exact mem_span_singleton.mpr ((px.dvd_or_dvd
        (mem_span_singleton.mp ((sup_le h₁ h₂) hn))).resolve_left (not_dvd_power px x_not_y n))
    · intro f hf
      obtain ⟨g, rfl⟩ := mem_span_singleton.mp hf
      refine ⟨⟨1, le_sup_left (a := H₁) (b := H₂) (mem_span_singleton.mpr ⟨g, by ring⟩)⟩,
        ⟨1, le_sup_right (a := H₁) (b := H₂) (mem_span_singleton.mpr ⟨g, by ring⟩)⟩⟩
  · intro h
    have hx : x ∈ H₁ ⊔ H₂ := h ▸ mem_span_singleton_self x
    change x ∈ (span ({x ^ 2} : Set R) ⊔ span {x * y}) at hx
    rw [← span_insert] at hx
    obtain ⟨a, b, hab⟩ := mem_span_pair.mp hx
    have heq : x * (a * x + b * y) = x * 1 := by linear_combination hab
    have heq' := mul_left_cancel₀ px.ne_zero heq
    have hconst := congrArg (MvPolynomial.constantCoeff : R →+* ℚ) heq'
    simp [x, y] at hconst
