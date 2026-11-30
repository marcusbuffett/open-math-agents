import OMAStatements.S_mo_79646
import Mathlib

open Set OMA.S_mo_79646

theorem OMA.solution : type_of% @OMA.S_mo_79646.main := by
  classical
  intro ι _ _ d k hcard hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let P := polytope ι
  let lower (a : ι → Fin k) (i : ι) : ℝ := (a i).val / (k : ℝ)
  let upper (a : ι → Fin k) (i : ι) : ℝ := ((a i).val + 1) / (k : ℝ)
  have hcell (a : ι → Fin k) (x : ι → ℝ) (h : x ∈ cell a) (i : ι) :
      lower a i ≤ x i ∧ x i ≤ upper a i := h i
  have hclosed : IsClosed P := by
    have he : P = (⋂ i, {x | x i ∈ Icc (0 : ℝ) 1}) ∩
        ⋂ (i : ι) (j : ι) (_ : i ≤ j), {x | x i ≤ x j} := by ext x; simp [P, polytope]
    rw [he]
    exact (isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply i) (continuous_apply j))
  let R : Set (ι → ℝ) := (⋂ i, {x | x i ∈ Ioo (0 : ℝ) 1}) ∩
      ⋂ (i : ι) (j : ι) (_ : i < j), {x | x i < x j}
  have hop : IsOpen R := by
    exact (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply i) (continuous_apply j))
  have hRP : R ⊆ P := by
    intro x hx
    refine ⟨fun i ↦ Ioo_subset_Icc_self (mem_iInter.mp hx.1 i), fun i j hij ↦ ?_⟩
    rcases eq_or_lt_of_le hij with rfl | hij
    · rfl
    · exact (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx.2 i) j) hij).le
  let B : Set (ι → Fin k) := {a | (cell a ∩ frontier P).Nonempty}
  let sides (b : ι × Bool) : Set (ι → Fin k) :=
    {a | if b.2 then (a b.1).val + 1 = k else (a b.1).val = 0}
  let diagonals (b : ι × ι × Fin 3) : Set (ι → Fin k) :=
    {a | b.1 ≠ b.2.1 ∧ (a b.1).val + 1 = (a b.2.1).val + b.2.2.val}
  have hsub : B ⊆ (⋃ b, sides b) ∪ ⋃ b, diagonals b := by
    rintro a ⟨x, hx, hb⟩
    rw [frontier, hclosed.closure_eq] at hb
    have hnR : x ∉ R := fun hr ↦ hb.2 ((interior_maximal hRP hop) hr)
    have hbdy : (∃ i, x i = 0 ∨ x i = 1) ∨ ∃ i j, i < j ∧ x i = x j := by
      by_contra! h
      apply hnR
      refine ⟨mem_iInter.mpr (fun i ↦ ?_), mem_iInter.mpr (fun i ↦ mem_iInter.mpr
        (fun j ↦ mem_iInter.mpr (fun hij ↦ ?_)))⟩
      · exact ⟨lt_of_le_of_ne (hb.1.1 i).1 (h.1 i).1.symm,
          lt_of_le_of_ne (hb.1.1 i).2 (h.1 i).2⟩
      · exact lt_of_le_of_ne (hb.1.2 i j hij.le) (h.2 i j hij)
    rcases hbdy with ⟨i, hi | hi⟩ | ⟨i, j, hij, he⟩
    · left
      refine mem_iUnion.mpr ⟨(i, false), ?_⟩
      have hx' := (hcell a x hx i).1
      rw [hi] at hx'
      have hh := (div_le_iff₀ hkR).mp hx'
      simp at hh
      simpa [sides] using hh
    · left
      refine mem_iUnion.mpr ⟨(i, true), ?_⟩
      have hx' := (hcell a x hx i).2
      rw [hi] at hx'
      have hh := (le_div_iff₀ hkR).mp hx'
      have hle : k ≤ (a i).val + 1 := by
        norm_num [upper] at hh
        exact_mod_cast hh
      have heq : (a i).val + 1 = k := by have := (a i).isLt; omega
      simpa [sides] using heq
    · right
      have h₁ : (a i).val ≤ (a j).val + 1 := by
        have hh := (hcell a x hx i).1.trans (he ▸ (hcell a x hx j).2)
        exact_mod_cast (div_le_div_iff_of_pos_right hkR).mp hh
      have h₂ : (a j).val ≤ (a i).val + 1 := by
        have hh := (hcell a x hx j).1.trans (he.symm ▸ (hcell a x hx i).2)
        exact_mod_cast (div_le_div_iff_of_pos_right hkR).mp hh
      let t : Fin 3 := ⟨(a i).val + 1 - (a j).val, by omega⟩
      exact mem_iUnion.mpr ⟨(i, j, t), hij.ne, by dsimp [t]; omega⟩
  let e : Fin (d + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  have hslice (i : ι) (S : Set (ι → Fin k))
      (hdet : ∀ a ∈ S, ∀ b ∈ S, (∀ j ≠ i, a j = b j) → a i = b i) : S.ncard ≤ k ^ d := by
    let f (a : ι → Fin k) (l : Fin d) := a (e ((e.symm i).succAbove l))
    have hfin : InjOn f S := by
      intro a ha b hb hf
      have hh (j : ι) (hj : j ≠ i) : a j = b j := by
        have hj' : e.symm j ≠ e.symm i := fun h ↦ hj (e.symm.injective h)
        obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hj'
        have hl' := congrFun hf l
        simpa [f, hl] using hl'
      funext j
      by_cases hj : j = i
      · subst j
        exact hdet a ha b hb hh
      · exact hh j hj
    simpa using Set.ncard_le_ncard_of_injOn (t := Set.univ) f (fun _ _ ↦ mem_univ _) hfin
  have hsides (b : ι × Bool) : (sides b).ncard ≤ k ^ d := by
    apply hslice b.1
    rintro a ha c hc _
    apply Fin.ext
    cases h : b.2 <;> simp [sides, h] at ha hc <;> omega
  have hdiags (b : ι × ι × Fin 3) : (diagonals b).ncard ≤ k ^ d := by
    apply hslice b.1
    intro a ha c hc hh
    have he := congrArg Fin.val (hh b.2.1 ha.1.symm)
    apply Fin.ext
    dsimp [diagonals] at ha hc
    omega
  constructor
  · calc
      B.ncard ≤ ((⋃ b, sides b) ∪ ⋃ b, diagonals b).ncard := ncard_le_ncard hsub
      _ ≤ (⋃ b, sides b).ncard + (⋃ b, diagonals b).ncard := ncard_union_le _ _
      _ ≤ (∑ _ : ι × Bool, k ^ d) + ∑ _ : ι × ι × Fin 3, k ^ d := by
        exact add_le_add ((ncard_iUnion_le_of_fintype sides).trans
          (Finset.sum_le_sum fun i _ ↦ hsides i)) ((ncard_iUnion_le_of_fintype diagonals).trans
          (Finset.sum_le_sum fun i _ ↦ hdiags i))
      _ = _ := by simp [hcard]; ring
  · let : Fintype (LinearExtension ι) := ‹Fintype ι›
    let rank := (Fintype.orderIsoFinOfCardEq (LinearExtension ι) hcard).symm
    let r (i : ι) : ℕ := (rank (toLinearExtension i)).val
    have hlt (i : ι) : r i < d + 1 := (rank (toLinearExtension i)).isLt
    have hr (i j : ι) (hij : i < j) : r i < r j := by
      apply rank.strictMono
      exact lt_of_le_of_ne (toLinearExtension.monotone hij.le) hij.ne
    let m := k / (d + 1)
    have hmul : (d + 1) * m ≤ k := Nat.mul_div_le _ _
    let f (u : ι → Fin m) (i : ι) : Fin k := ⟨r i * m + (u i).val, by
      calc
        _ < (r i + 1) * m := by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left (u i).isLt _
        _ ≤ (d + 1) * m := Nat.mul_le_mul_right _ (hlt i)
        _ ≤ k := hmul⟩
    have hf (u : ι → Fin m) : cell (f u) ⊆ P := by
      intro x hx
      refine ⟨fun i ↦ ⟨(by positivity : 0 ≤ lower (f u) i).trans (hcell _ _ hx i).1,
        (hcell _ _ hx i).2.trans ?_⟩, fun i j hij ↦ ?_⟩
      · apply (div_le_one hkR).2
        exact_mod_cast (show (f u i).val + 1 ≤ k from (f u i).isLt)
      · rcases eq_or_lt_of_le hij with rfl | hij
        · rfl
        · refine (hcell _ _ hx i).2.trans (le_trans ?_ (hcell _ _ hx j).1)
          apply (div_le_div_iff_of_pos_right hkR).2
          exact_mod_cast (show (f u i).val + 1 ≤ (f u j).val from calc
            _ ≤ (r i + 1) * m := by
              have hi := (u i).isLt
              dsimp [f]
              rw [Nat.add_mul, one_mul]
              omega
            _ ≤ r j * m := Nat.mul_le_mul_right _ (hr i j hij)
            _ ≤ _ := Nat.le_add_right _ _)
    have hinj : Function.Injective f := by
      intro a b h
      funext i
      apply Fin.ext
      have hh := congrArg Fin.val (congrFun h i)
      dsimp [f] at hh
      omega
    simpa [hcard, m] using Set.ncard_le_ncard_of_injOn
      (s := Set.univ) f (fun u _ ↦ hf u) hinj.injOn
