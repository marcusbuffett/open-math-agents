import OMAStatements.S_mo_267090

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_267090.main := by
  intro G _ _ p _ hG A hA hmax hprime
  let _ : Group.IsNilpotent G := hG.isNilpotent
  let Z := (center G).subgroupOf A
  let q := QuotientGroup.mk' Z
  refine ⟨?_, ?_⟩
  · exact SetLike.exists_of_lt ((Group.normalizerCondition_of_isNilpotent (G := G)) A (lt_top_iff_ne_top.mpr hA))
  · intro x hx a ha
    constructor
    · intro hax
      by_contra hn
      let D := (centralizer ({x} : Set G)).subgroupOf A
      have hZD : Z ≤ D := fun y hy =>
        mem_centralizer_iff.mpr fun z hz => by
          have hz' : z = x := Set.mem_singleton_iff.mp hz
          subst z
          exact (mem_center_iff.mp hy) x
      let y : A := ⟨a, ha⟩
      have hyD : y ∈ D := mem_centralizer_iff.mpr fun z hz => by
        have hz' : z = x := Set.mem_singleton_iff.mp hz
        subst z
        exact hax.eq.symm
      have hyq : q y ≠ 1 := fun he => hn ((QuotientGroup.eq_one_iff (N := Z) y).mp he)
      let _ : Fact ((Nat.card (A ⧸ Z)).Prime) := ⟨hprime⟩
      have hq : D.map q = ⊤ := by
        rcases (D.map q).eq_bot_or_eq_top_of_prime_card with hbot | htop
        · have hy := mem_map_of_mem q hyD
          rw [hbot, mem_bot] at hy
          exact (hyq hy).elim
        · exact htop
      have hD : D = ⊤ := by
        have hker : q.ker ≤ D := by simpa [q] using hZD
        rw [← comap_map_eq_self hker, hq, comap_top]
      apply hx
      rw [← hmax, mem_centralizer_iff]
      intro z hz
      have hzD : (⟨z, hz⟩ : A) ∈ D := by rw [hD]; exact mem_top _
      exact (mem_centralizer_iff.mp hzD) x (Set.mem_singleton x) |>.symm
    · intro hz
      exact ((mem_center_iff.mp hz) x).symm
