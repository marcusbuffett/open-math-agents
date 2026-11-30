import OMAStatements.S_mo_438314

open OMA.S_mo_438314
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_438314.main := by
  classical
  intro M _ ι
  constructor
  · rintro ⟨f, hf⟩
    let d : (ι →₀ ℕ) →+ ℕ := Finsupp.liftAddHom (fun _ : ι => AddMonoidHom.id ℕ)
    refine ⟨d.comp f, fun i => (Finsupp.applyAddHom i).comp f, ?_, ?_⟩
    · exact fun x y h => hf (Finsupp.ext h)
    · intro x s
      change (∑ i ∈ s, f x i) ≤ d (f x)
      have hsum : (∑ i ∈ s, f x i) = ∑ i ∈ s ∩ (f x).support, f x i := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro i hi hnot
        exact Finsupp.notMem_support_iff.mp (fun his => hnot (Finset.mem_inter.mpr ⟨hi, his⟩))
      rw [hsum]
      exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  · rintro ⟨d, h, hsep, hbound⟩
    have hs (x : M) : (Function.support fun i => h i x).Finite := by
      by_contra hn
      have hinf : (Function.support fun i => h i x).Infinite := hn
      obtain ⟨s, hsub, hcard⟩ := hinf.exists_subset_card_eq (d x + 1)
      have hcount : s.card ≤ ∑ i ∈ s, h i x := by
        simpa using (Finset.sum_le_sum fun i hi =>
          Nat.one_le_iff_ne_zero.mpr (hsub hi) : (∑ _i ∈ s, 1) ≤ ∑ i ∈ s, h i x)
      have hle := hcount.trans (hbound x s)
      rw [hcard] at hle
      exact Nat.not_succ_le_self (d x) hle
    let f : M →+ (ι →₀ ℕ) :=
      { toFun := fun x => Finsupp.ofSupportFinite (fun i => h i x) (hs x)
        map_zero' := Finsupp.ext fun i => (h i).map_zero
        map_add' := fun x y => Finsupp.ext fun i => (h i).map_add x y }
    exact ⟨f, fun {x y} hxy => hsep x y (fun i => congrArg (fun g : ι →₀ ℕ => g i) hxy)⟩
