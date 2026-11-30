import OMAStatements.S_mo_496333

open OMA.S_mo_496333

theorem OMA.solution : type_of% @OMA.S_mo_496333.main := by
  intro G _ _ _ H _ _
  let p : G → ℝ := fun x => ∏ h ∈ (Finset.univ : Finset H).erase 1, dist x (h : G)
  have hp : ∀ x, 0 ≤ p x := fun _ => Finset.prod_nonneg fun _ _ => dist_nonneg
  have hpc : Continuous p := continuous_finsetProd _ fun _ _ => continuous_id.dist continuous_const
  have hpz (x : G) : p x = 0 ↔ x ∈ H ∧ x ≠ 1 := by
    simp only [p, Finset.prod_eq_zero_iff, Finset.mem_erase, Finset.mem_univ, and_true,
      dist_eq_zero]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h.property, fun he => hh (Subtype.ext he)⟩
    · rintro ⟨hx, hn⟩
      exact ⟨⟨x, hx⟩, fun he => hn (congrArg Subtype.val he), rfl⟩
  let f : G → ℝ := fun x => p x + p x⁻¹
  have hf x : 0 ≤ f x := add_nonneg (hp x) (hp _)
  have hfz (x : G) : f x = 0 ↔ x ∈ H ∧ x ≠ 1 := by
    change p x + p x⁻¹ = 0 ↔ _
    rw [add_eq_zero_iff_of_nonneg (hp x) (hp _), hpz, hpz]
    exact ⟨And.left, fun h => ⟨h, H.inv_mem h.1, inv_ne_one.mpr h.2⟩⟩
  have hz (g : H → G) : energy f g = 0 ↔
      ∀ i j, j ≠ i → g i * (g j)⁻¹ ∈ H ∧ g i * (g j)⁻¹ ≠ 1 := by
    simp only [energy, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hf _)]
    simp only [Finset.mem_univ, true_implies]
    constructor
    · intro h i j hj
      exact (hfz _).mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hf _)).mp
        (h i) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩))
    · intro h i
      exact Finset.sum_eq_zero fun j hj => (hfz _).mpr (h i j (Finset.mem_erase.mp hj).1)
  have hnonneg (g : H → G) : 0 ≤ energy f g :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _) (by norm_num)
  have hr (g : H → G) (a : G) (e : H ≃ H)
      (he : ∀ i, g i = (e i : G) * a) : energy f g = 0 := by
    apply (hz g).mpr
    intro i j hj
    rw [he i, he j, mul_inv_rev, mul_assoc, ← mul_assoc a, mul_inv_cancel, one_mul]
    refine ⟨H.mul_mem (e i).property (H.inv_mem (e j).property), ?_⟩
    intro heq
    have hv : (e i : G) = e j := mul_inv_eq_one.mp heq
    exact hj (e.injective (Subtype.ext hv.symm))
  refine ⟨f, hpc.add (hpc.comp continuous_inv), ?_, ?_⟩
  · intro x
    dsimp [f]
    rw [inv_inv, add_comm]
  · intro g
    constructor
    · intro h
      have hzero : energy f g = 0 := le_antisymm
        ((hr Subtype.val 1 (Equiv.refl H) (by simp)) ▸ h Subtype.val) (hnonneg g)
      have hmem (i : H) : g i * (g 1)⁻¹ ∈ H := by
        by_cases hi : (1 : H) = i
        · subst i
          simp
        · exact ((hz g).mp hzero i 1 hi).1
      let k : H → H := fun i => ⟨g i * (g 1)⁻¹, hmem i⟩
      have hk : Function.Injective k := by
        intro i j hij
        by_contra hn
        have hv : g i = g j := mul_right_cancel (congrArg Subtype.val hij)
        exact ((hz g).mp hzero i j (Ne.symm hn)).2 (by rw [hv, mul_inv_cancel])
      refine ⟨g 1, Equiv.ofBijective k ⟨hk, Finite.surjective_of_injective hk⟩, ?_⟩
      intro i
      change g i = g i * (g 1)⁻¹ * g 1
      simp [mul_assoc]
    · rintro ⟨a, e, he⟩ k
      rw [hr g a e he]
      exact hnonneg k
