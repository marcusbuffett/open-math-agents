import OMAStatements.S_mo_317024
import Mathlib

open Finset OMA.S_mo_317024

private theorem mem_motifs {m : ℕ} {s : Finset ℕ} :
    s ∈ motifs m ↔ (∀ j ∈ s, 1 ≤ j ∧ j ≤ m) ∧ ∀ j ∈ s, j + 1 ∉ s := by
  simp [motifs, subset_iff]

private theorem split_motifs (m : ℕ) :
    motifs (m + 2) = motifs (m + 1) ∪ (motifs m).image (insert (m + 2)) := by
  ext s
  simp only [mem_union, mem_image]
  constructor
  · intro h
    obtain ⟨hr, hg⟩ := mem_motifs.mp h
    by_cases ht : m + 2 ∈ s
    · refine Or.inr ⟨s.erase (m + 2), mem_motifs.mpr ⟨?_, ?_⟩, insert_erase ht⟩
      · intro i hi
        obtain ⟨hne, his⟩ := mem_erase.mp hi
        have hgap : i + 1 ≠ m + 2 := fun he => hg i his (he ▸ ht)
        obtain ⟨hl, hu⟩ := hr i his
        exact ⟨hl, by omega⟩
      · exact fun i hi hj => hg i (mem_of_mem_erase hi) (mem_of_mem_erase hj)
    · refine Or.inl (mem_motifs.mpr ⟨?_, hg⟩)
      intro i hi
      obtain ⟨hl, hu⟩ := hr i hi
      have hne : i ≠ m + 2 := fun he => ht (he ▸ hi)
      exact ⟨hl, by omega⟩
  · rintro (hs | ⟨t, ht, rfl⟩)
    · obtain ⟨hr, hg⟩ := mem_motifs.mp hs
      exact mem_motifs.mpr ⟨fun i hi => ⟨(hr i hi).1, by have := (hr i hi).2; omega⟩, hg⟩
    · obtain ⟨hr, hg⟩ := mem_motifs.mp ht
      refine mem_motifs.mpr ⟨?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · omega
        · exact ⟨(hr i hi).1, by have := (hr i hi).2; omega⟩
      · intro i hi hj
        rcases mem_insert.mp hi with rfl | hi <;>
          rcases mem_insert.mp hj with he | hj
        · omega
        · have := (hr _ hj).2
          omega
        · have := (hr i hi).2
          omega
        · exact hg i hi hj

private theorem motifs_zero : motifs 0 = {∅} := by
  ext s
  rw [mem_motifs, mem_singleton]
  constructor
  · intro h
    exact eq_empty_iff_forall_notMem.mpr (fun j hj => by have := h.1 j hj; omega)
  · rintro rfl
    simp

private theorem motifs_one : motifs 1 = {∅, {1}} := by
  ext s
  rw [mem_motifs]
  constructor
  · intro h
    by_cases hs : 1 ∈ s
    · have he : s = {1} := by
        ext j
        rw [mem_singleton]
        exact ⟨fun hj => by have := h.1 j hj; omega, fun he => he.symm ▸ hs⟩
      simp [he]
    · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
        hs ((show j = 1 by have := h.1 j hj; omega) ▸ hj)
      simp [he]
  · simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl) <;> simp

private theorem counts_and_classes (N : ℕ) (m : ℕ) :
    ∀ e : ℕ, let F := (motifs m).filter (fun s => energy N s = e)
      counts N m e = F.card ∧ classes N m e = F.image (signature N) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | m
    · intro e
      by_cases h : e = 0
      · subst e
        simp [counts, classes, motifs_zero, filter_singleton, energy, signature]
      · simp [counts, classes, motifs_zero, filter_singleton, energy, h, Ne.symm h]
    · intro e
      by_cases h₀ : e = 0
      · subst e
        by_cases h₁ : N - 1 = 0 <;>
          simp [counts, classes, motifs_one, filter_insert, filter_singleton, image_insert,
            energy, signature, h₁, eq_comm (a := 0) (b := N - 1)]
      · by_cases h₁ : e = N - 1
        · have hz : N - 1 ≠ 0 := fun he => h₀ (h₁.trans he)
          simp [counts, classes, motifs_one, filter_insert, filter_singleton,
            energy, signature, h₁, hz, Ne.symm hz]
        · simp [counts, classes, motifs_one, filter_insert, filter_singleton, energy,
            h₀, h₁, Ne.symm h₀, Ne.symm h₁]
    · intro e
      let w := (m + 2) * (N - (m + 2))
      let F (k a : ℕ) := (motifs k).filter (fun s => energy N s = a)
      let append : Finset ℕ → Finset ℕ := insert (m + 2)
      have fresh (s : Finset ℕ) (hs : s ∈ motifs m) : m + 2 ∉ s :=
        fun h => by have := (mem_motifs.mp hs).1 _ h; omega
      have energy_append (s : Finset ℕ) (hs : s ∈ motifs m) :
          energy N (append s) = w + energy N s :=
        sum_insert (fresh s hs)
      have signature_append (s : Finset ℕ) (hs : s ∈ motifs m) :
          signature N (append s) = min (m + 2) (N - (m + 2)) ::ₘ signature N s := by
        simp [signature, append, insert_val_of_notMem (fresh s hs)]
      have split : F (m + 2) e = F (m + 1) e ∪
          if w ≤ e then (F m (e - w)).image append else ∅ := by
        unfold F
        rw [split_motifs, filter_union]
        congr 1
        ext s
        by_cases he : w ≤ e
        · simp only [if_pos he, mem_filter, mem_image]
          constructor
          · rintro ⟨⟨t, ht, rfl⟩, hs⟩
            exact ⟨t, ⟨ht, by rw [energy_append t ht] at hs; omega⟩, rfl⟩
          · rintro ⟨t, ⟨ht, hweight⟩, rfl⟩
            exact ⟨⟨t, ht, rfl⟩, by rw [energy_append t ht]; omega⟩
        · simp only [if_neg he, mem_filter, mem_image, notMem_empty, iff_false]
          rintro ⟨⟨t, ht, rfl⟩, hs⟩
          rw [energy_append t ht] at hs
          omega
      have disj : Disjoint (F (m + 1) e) ((F m (e - w)).image append) := by
        rw [disjoint_left]
        intro s hs ht
        obtain ⟨t, _, rfl⟩ := mem_image.mp ht
        have hb := (mem_motifs.mp (mem_filter.mp hs).1).1 (m + 2) (mem_insert_self _ _)
        omega
      have inj : Set.InjOn append (F m (e - w)) := by
        intro a ha b hb hab
        have ha' := fresh a (mem_filter.mp ha).1
        have hb' := fresh b (mem_filter.mp hb).1
        simpa [append, erase_insert ha', erase_insert hb'] using congrArg (fun s => s.erase (m + 2)) hab
      obtain ⟨c₁, s₁⟩ := ih (m + 1) (by omega) e
      obtain ⟨c₀, s₀⟩ := ih m (by omega) (e - w)
      change counts N (m + 2) e = (F (m + 2) e).card ∧
        classes N (m + 2) e = (F (m + 2) e).image (signature N)
      rw [split, counts, classes, c₁, s₁]
      by_cases he : w ≤ e
      · simp only [show (m + 2) * (N - (m + 2)) = w from rfl, if_pos he]
        refine ⟨by rw [card_union_of_disjoint disj, card_image_of_injOn inj, c₀], ?_⟩
        rw [image_union, s₀, image_image, image_image]
        congr 1
        apply image_congr
        exact fun s hs => (signature_append s (mem_filter.mp hs).1).symm
      · simp [show (m + 2) * (N - (m + 2)) = w from rfl, he, F]

private theorem energy_bound {N : ℕ} {s : Finset ℕ} (hs : s ∈ motifs (N - 1)) :
    energy N s ≤ N^3 := by
  have hr := (mem_motifs.mp hs).1
  have hcard : s.card ≤ N := by
    simpa using card_le_card (show s ⊆ range N from fun j hj =>
      mem_range.mpr (by have := hr j hj; omega))
  calc
    energy N s ≤ ∑ _j ∈ s, N * N := sum_le_sum fun j hj =>
      Nat.mul_le_mul (by have := hr j hj; omega) (Nat.sub_le _ _)
    _ ≤ N^3 := by
      rw [sum_const, smul_eq_mul, pow_succ, pow_two]
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (N * N) hcard
theorem OMA.solution : type_of% @OMA.S_mo_317024.main := by
  refine ⟨fun N m e => counts_and_classes N m e, fun N _ hs => energy_bound hs, ?_, ?_⟩
  · intro N
    dsimp only
    unfold collisionCounts
    apply Prod.ext
    · dsimp only
      congr 1
      ext e
      have h := (counts_and_classes N (N - 1) e).1
      rw [mem_filter, mem_filter, h]
      constructor
      · rintro ⟨_, he⟩
        obtain ⟨s, hs⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two he)
        exact ⟨mem_image.mpr ⟨s, (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩, he⟩
      · rintro ⟨he, hcount⟩
        obtain ⟨s, hs, rfl⟩ := mem_image.mp he
        exact ⟨mem_range.mpr (Nat.lt_succ_of_le (energy_bound hs)), hcount⟩
    · dsimp only
      congr 1
      ext e
      have h := (counts_and_classes N (N - 1) e).2
      rw [mem_filter, mem_filter, h]
      constructor
      · rintro ⟨_, he⟩
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two he)
        obtain ⟨s, hs, _⟩ := mem_image.mp ht
        exact ⟨mem_image.mpr ⟨s, (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩, he⟩
      · rintro ⟨he, hcount⟩
        obtain ⟨s, hs, rfl⟩ := mem_image.mp he
        exact ⟨mem_range.mpr (Nat.lt_succ_of_le (energy_bound hs)), hcount⟩
  · intro N x y hx hy
    simp only [min_def]
    split <;> split <;> omega
