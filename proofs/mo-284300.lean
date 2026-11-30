import OMAStatements.S_mo_284300

open OMA.S_mo_284300
open scoped BigOperators LinearAlgebra.Projectivization
open Finset

private theorem card_points_in {K V : Type} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [Finite V] (W : Submodule K V) :
    Nat.card {P : ℙ K V // P.submodule ≤ W} = Nat.card (ℙ K W) := by
  classical
  let f := Projectivization.map W.subtype W.subtype_injective
  have hf (P : ℙ K W) : (f P).submodule ≤ W := by
    induction P using Projectivization.ind with
    | h v hv =>
      have hv' : (v : V) ≠ 0 := W.subtype_injective.ne hv
      have he : f (Projectivization.mk K v hv) = Projectivization.mk K (v : V) hv' :=
        Projectivization.map_mk _ _ _ _
      rw [he]
      rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact v.property
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective (fun P => (⟨f P, hf P⟩ : {P : ℙ K V // P.submodule ≤ W}))
  constructor
  · intro P Q h
    exact Projectivization.map_injective W.subtype W.subtype_injective (congrArg Subtype.val h)
  · rintro ⟨P, hP⟩
    induction P using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hP
      refine ⟨Projectivization.mk K (⟨v, hP⟩ : W) (fun h => hv (congrArg Subtype.val h)), ?_⟩
      apply Subtype.ext
      exact Projectivization.map_mk W.subtype W.subtype_injective _ _

theorem OMA.solution : type_of% @OMA.S_mo_284300.main := by
  classical
  intro K V _ _ _ _ _ n d _ hn H hH hdim
  let : Finite V := Module.finite_of_finite K
  let := Fintype.ofFinite (ℙ K V)
  let A (P : ℙ K V) := univ.filter fun i => P.submodule ≤ H i
  let B : Finset (Fin d × Fin d) := (univ : Finset (Fin d)).offDiag
  let bound := ∑ j ∈ range (n - 1), Nat.card K ^ j
  have hcard (i j : Fin d) (hij : i ≠ j) :
      (univ.filter fun P : ℙ K V => P.submodule ≤ H i ⊓ H j).card ≤ bound := by
    have hlt : H i ⊓ H j < H i := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro he
      have hle : H i ≤ H j := inf_eq_left.mp he
      exact hij (hH (Submodule.eq_of_le_of_finrank_le hle (by rw [hdim, hdim])))
    have hdim' : Module.finrank K ↥(H i ⊓ H j) ≤ n - 1 := by
      have h := Submodule.finrank_lt_finrank_of_lt hlt
      rw [hdim] at h
      omega
    have hc : (univ.filter fun P : ℙ K V => P.submodule ≤ H i ⊓ H j).card =
        Nat.card {P : ℙ K V // P.submodule ≤ H i ⊓ H j} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hc, card_points_in, Projectivization.card_of_finrank K _ rfl]
    apply sum_le_sum_of_subset
    exact range_mono hdim'
  calc
    _ = ∑ k ∈ Icc n d, ∑ P : ℙ K V,
          if incidentCount H P = k then k * (k - 1) else 0 := by
      apply sum_congr rfl
      intro k _
      rw [← sum_filter]
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]
    _ ≤ ∑ P : ℙ K V, (A P).offDiag.card := by
      rw [sum_comm]
      apply sum_le_sum
      intro P _
      rw [← sum_filter, offDiag_card, ← Nat.mul_sub_one]
      change (∑ k ∈ (Icc n d).filter (fun k => incidentCount H P = k), k * (k - 1)) ≤
        incidentCount H P * (incidentCount H P - 1)
      by_cases hp : incidentCount H P ∈ Icc n d
      · rw [show (Icc n d).filter (fun k => incidentCount H P = k) = {incidentCount H P} by
          ext x
          constructor
          · intro hx
            rw [mem_singleton]
            exact (mem_filter.mp hx).2.symm
          · intro hx
            rw [mem_singleton] at hx
            subst x
            exact mem_filter.mpr ⟨hp, rfl⟩]
        simp
      · rw [show (Icc n d).filter (fun k => incidentCount H P = k) = ∅ by
          ext x
          simp only [mem_filter, notMem_empty, iff_false]
          rintro ⟨hx, he⟩
          exact hp (he ▸ hx)]
        simp
    _ = ∑ p ∈ B, (univ.filter fun P : ℙ K V => P.submodule ≤ H p.1 ⊓ H p.2).card := by
      have hA (P : ℙ K V) : (A P).offDiag = B.filter fun p =>
          P.submodule ≤ H p.1 ⊓ H p.2 := by
        ext p
        simp only [A, B, mem_offDiag, mem_filter, mem_univ, true_and, le_inf_iff]
        tauto
      simp only [hA, card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ ≤ ∑ _p ∈ B, bound := by
      apply sum_le_sum
      intro p hp
      exact hcard p.1 p.2 (mem_offDiag.mp hp).2.2
    _ = _ := by simp [B, offDiag_card, Nat.mul_sub_one, bound]
