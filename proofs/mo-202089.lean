import OMAStatements.S_mo_202089
import Mathlib

open Finset OMA.S_mo_202089

private theorem excludes_iff {m n s t : ℕ} (B : Fin n → Finset (Fin m)) :
    excludes s t B ↔ ¬ contains s t B := by
  constructor
  · rintro h ⟨R, C, hR, hC, hfilled⟩
    have hc : C ⊆ univ.filter (fun j => R ⊆ B j) :=
      fun j hj => mem_filter.mpr ⟨mem_univ _, hfilled j hj⟩
    exact (not_le_of_gt (h R hR)) (hC ▸ card_le_card hc)
  · intro h R hR
    by_contra! hle
    obtain ⟨C, hC, hcard⟩ := exists_subset_card_eq hle
    exact h ⟨R, C, hR, hcard, fun j hj => (mem_filter.mp (hC hj)).2⟩

private theorem count_rectangles {m n s t : ℕ} (B : Fin n → Finset (Fin m))
    (hB : excludes s t B) :
    (∑ j, (B j).card.choose s) ≤ m.choose s * (t - 1) := by
  let rows := (univ : Finset (Fin m)).powersetCard s
  calc
    (∑ j, (B j).card.choose s) =
        ∑ j : Fin n, ∑ R ∈ rows, if R ⊆ B j then 1 else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← card_filter, ← card_powersetCard]
      congr 1
      ext R
      simp [rows, mem_powersetCard, and_comm]
    _ = ∑ R ∈ rows, (univ.filter fun j => R ⊆ B j).card := by
      rw [sum_comm]
      simp only [card_filter]
    _ ≤ ∑ _R ∈ rows, (t - 1) := by
      apply sum_le_sum
      intro R hR
      have h := hB R (mem_powersetCard.mp hR).2
      omega
    _ = m.choose s * (t - 1) := by simp [rows]

theorem OMA.solution : type_of% @OMA.S_mo_202089.main := by
  intro m n s t hs ht
  let good := (univ : Finset (Fin n → Finset (Fin m))).filter (excludes s t)
  have hgood (B : Fin n → Finset (Fin m)) : B ∈ good ↔ excludes s t B := by
    simp [good]
  let empty : Fin n → Finset (Fin m) := fun _ => ∅
  have hempty : empty ∈ good := by
    apply (hgood _).mpr
    intro R hR
    have hnon : R ≠ ∅ := by
      intro h
      simp [h] at hR
      omega
    have hfil : (univ.filter fun j => R ⊆ empty j) = ∅ := by
      ext j
      simp [empty, hnon]
    simpa [hfil] using ht
  obtain ⟨Bopt, hBopt, hmax⟩ := good.exists_max_image occupied ⟨empty, hempty⟩
  have heq : good.sup occupied = occupied Bopt :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup hBopt)
  constructor
  · intro k
    change (∀ B : Fin n → Finset (Fin m), k ≤ occupied B → contains s t B) ↔
      good.sup occupied + 1 ≤ k
    rw [heq]
    constructor
    · intro h
      by_contra! hlt
      exact (excludes_iff _).mp ((hgood _).mp hBopt) (h Bopt (by omega))
    · intro h B hcard
      by_contra hbad
      have hle := hmax B ((hgood B).mpr ((excludes_iff B).mpr hbad))
      omega
  · intro B h
    by_contra hbad
    exact (not_le_of_gt h) (count_rectangles B ((excludes_iff B).mpr hbad))
