import OMAStatements.S_mo_291748
import Mathlib

open OMA.S_mo_291748

private theorem spanSingletonLe {R : Type*} [CommRing R] {x : R} {I : Ideal R} :
    Ideal.span ({x} : Set R) ≤ I ↔ x ∈ I := by
  simp [Ideal.span_le]

theorem OMA.solution : type_of% @OMA.S_mo_291748.main := by
  classical
  intro R _ I
  have principal_sum : I ≤ ⨆ x : I, Ideal.span ({(x : R)} : Set R) := by
    intro a ha
    exact le_iSup (fun x : I => Ideal.span ({(x : R)} : Set R)) ⟨a, ha⟩
      (Ideal.subset_span (Set.mem_singleton a))
  constructor
  · intro h
    obtain ⟨⟨x, hxI⟩, hx⟩ := h _ principal_sum
    have hI : I = Ideal.span ({x} : Set R) :=
      le_antisymm hx (spanSingletonLe.mpr hxI)
    have hn : ¬ I ≤ ⨆ a : {a : R // ¬ a ∣ x}, Ideal.span ({(a : R)} : Set R) := by
      intro hle
      obtain ⟨a, ha⟩ := h _ hle
      exact a.property (Ideal.mem_span_singleton.mp (ha hxI))
    refine ⟨x, hI, ⨆ a : {a : R // ¬ a ∣ x}, Ideal.span ({(a : R)} : Set R), ?_, ?_⟩
    · ext a
      change a ∈ (⨆ b : {b : R // ¬ b ∣ x}, Ideal.span ({(b : R)} : Set R)) ↔
        ¬ a ∣ x
      constructor
      · intro ha hd
        apply hn
        rw [hI, spanSingletonLe]
        exact (spanSingletonLe.mpr ha) (Ideal.mem_span_singleton.mpr hd)
      · intro ha
        exact le_iSup (fun b : {b : R // ¬ b ∣ x} =>
          Ideal.span ({(b : R)} : Set R)) ⟨a, ha⟩ (Ideal.subset_span (Set.mem_singleton a))
    · intro htop
      exact hn (htop ▸ le_top)
  · rintro ⟨x, rfl, M, hM, _⟩ A J hle
    by_contra hn
    have hall : ∀ i, J i ≤ M := by
      intro i a ha
      change a ∈ (M : Set R)
      rw [hM]
      intro hd
      exact hn ⟨i, spanSingletonLe.mpr
        ((spanSingletonLe.mpr ha) (Ideal.mem_span_singleton.mpr hd))⟩
    have hx : x ∈ (M : Set R) := (hle.trans (iSup_le hall))
      (Ideal.subset_span (Set.mem_singleton x))
    rw [hM] at hx
    exact hx (dvd_refl x)
