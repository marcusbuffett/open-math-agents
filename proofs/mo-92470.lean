import OMAStatements.S_mo_92470

open OMA.S_mo_92470
open scoped BigOperators

open Finset

private theorem card_sums {m n : ℕ} (A : Fin m → Fin n → ℕ) :
    (sums A).card ≤ 2 ^ n := by
  classical
  unfold sums
  simpa using (Finset.card_image_le (s := univ) (f := selectedSum A))

theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  classical
  intro m n B A b _ _
  dsimp only
  let e := halfSplit n
  let L := fun i j => A i (e (Sum.inl j))
  let R := fun i j => A i (e (Sum.inr j))
  let z : Fin m → ℤ := fun i => b i
  have hsplit (x : Fin n → Bool) :
      selectedSum A x = selectedSum L (x ∘ e ∘ Sum.inl) +
        selectedSum R (x ∘ e ∘ Sum.inr) := by
    funext i
    unfold selectedSum
    rw [← e.sum_comp]
    exact Fintype.sum_sum_type _
  refine ⟨card_sums L, card_sums R, ?_⟩
  change (∃ x, selectedSum A x = z) ↔ ∃ y ∈ sums L, z - y ∈ sums R
  constructor
  · rintro ⟨x, hx⟩
    let u := x ∘ e ∘ Sum.inl
    let v := x ∘ e ∘ Sum.inr
    have h := (hsplit x).symm.trans hx
    refine ⟨selectedSum L u, mem_image_of_mem _ (mem_univ u), ?_⟩
    have he : z - selectedSum L u = selectedSum R v := by
      rw [← h, add_sub_cancel_left]
    rw [he]
    exact mem_image_of_mem _ (mem_univ v)
  · rintro ⟨y, hy, hz⟩
    obtain ⟨u, _, hu⟩ := mem_image.mp hy
    obtain ⟨v, _, hv⟩ := mem_image.mp hz
    let x := Sum.elim u v ∘ e.symm
    refine ⟨x, (hsplit x).trans ?_⟩
    have hl : x ∘ e ∘ Sum.inl = u := by ext j; simp [x]
    have hr : x ∘ e ∘ Sum.inr = v := by ext j; simp [x]
    rw [hl, hr, hu, hv, add_sub_cancel]
