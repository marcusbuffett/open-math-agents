import OMAStatements.S_mo_504299

open OMA.S_mo_504299
open scoped BigOperators

private theorem subset_step {n : ℕ} (s : Finset (Permutation n)) :
    s ⊆ closureStep s :=
  (Finset.subset_union_left (s₁ := s)).trans Finset.subset_union_left

private theorem closed_table {n : ℕ} (s : Finset (Permutation n)) :
    closureStep (closureTable s (Fintype.card (Permutation n))) =
      closureTable s (Fintype.card (Permutation n)) := by
  have growth (k : ℕ) (h : closureStep (closureTable s k) ≠ closureTable s k) :
      k + 1 ≤ (closureTable s k).card := by
    induction k with
    | zero => exact Finset.card_pos.mpr ⟨1, by simp [closureTable]⟩
    | succ k ih =>
      have hn : closureStep (closureTable s k) ≠ closureTable s k := by
        intro he
        apply h
        change closureStep (closureStep (closureTable s k)) = closureStep (closureTable s k)
        exact congrArg closureStep he
      have hl : (closureTable s k).card < (closureTable s (k + 1)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_step _, Ne.symm hn⟩)
      have hg := ih hn
      omega
  by_contra h
  have := growth _ h
  have := Finset.card_le_univ (closureTable s (Fintype.card (Permutation n)))
  omega

private theorem table_subgroup {n : ℕ} (s : Finset (Permutation n)) (k : ℕ) :
    ∀ g ∈ closureTable s k, g ∈ Subgroup.closure (s : Set (Permutation n)) := by
  induction k with
  | zero =>
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hs
    · exact (Subgroup.closure _).one_mem
    · exact Subgroup.subset_closure hs
  | succ k ih =>
    intro g hg
    change g ∈ closureStep (closureTable s k) at hg
    simp only [closureStep, Finset.mem_union, Finset.mem_image, Finset.mem_product] at hg
    rcases hg with (hg | ⟨x, hx, rfl⟩) | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    · exact ih _ hg
    · exact Subgroup.inv_mem _ (ih _ hx)
    · exact Subgroup.mul_mem _ (ih _ hx) (ih _ hy)

private theorem generates_correct {n : ℕ} (s : Finset (Permutation n)) :
    generates s = true ↔ Subgroup.closure (s : Set (Permutation n)) = ⊤ := by
  rw [generates, decide_eq_true_eq]
  let t := closureTable s (Fintype.card (Permutation n))
  change t = Finset.univ ↔ _
  constructor
  · intro h
    apply top_unique
    intro g _
    exact table_subgroup s _ g (h ▸ Finset.mem_univ g)
  · intro h
    have hsubset (k : ℕ) : insert 1 s ⊆ closureTable s k := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (subset_step _)
    have hclosed : closureStep t = t := closed_table s
    let H : Subgroup (Permutation n) :=
      { carrier := (t : Set (Permutation n))
        one_mem' := hsubset _ (Finset.mem_insert_self ..)
        inv_mem' := fun {x} hx => by
          change x⁻¹ ∈ t
          rw [← hclosed]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
        mul_mem' := fun {x y} hx hy => by
          change x * y ∈ t
          rw [← hclosed]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩) }
    have hle : Subgroup.closure (s : Set (Permutation n)) ≤ H :=
      (Subgroup.closure_le H).mpr (fun _ hg => hsubset _ (Finset.mem_insert_of_mem hg))
    rw [h] at hle
    exact Finset.eq_univ_of_forall fun g => hle (Subgroup.mem_top g)

theorem OMA.solution : type_of% @OMA.S_mo_504299.main := by
  intro n k
  unfold tickets
  constructor
  · exact Finset.sort_nodup (candidates n k) ticketLE
  · intro s
    rw [Finset.mem_sort]
    simp [candidates, Finset.mem_powersetCard, irredundant, generates_correct,
      ← Bool.not_eq_true]
