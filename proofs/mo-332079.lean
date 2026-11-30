import OMAStatements.S_mo_332079

open OMA.S_mo_332079
open scoped BigOperators

open Polynomial

private theorem countOffLine (d : ℕ) :
    Fintype.card (OffLine d) = (d + 1).choose 2 := by
  simp only [OffLine, Fintype.card_sigma, Fintype.card_fin]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [ih, add_comm]

private theorem vanishingDimension (K : Type) [Field K] (s : Finset K) (b : ℕ) :
    Module.finrank K (LinearMap.ker (evalPoints K s b)) = b - s.card := by
  classical
  have : FiniteDimensional K (degreeLT K b) :=
    FiniteDimensional.of_injective (degreeLTEquiv K b).toLinearMap
      (degreeLTEquiv K b).injective
  have hdim : Module.finrank K (degreeLT K b) = b := by
    rw [(degreeLTEquiv K b).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let f := evalPoints K s b
  change Module.finrank K f.ker = _
  have hsum := f.finrank_range_add_finrank_ker
  rw [hdim] at hsum
  by_cases h : s.card ≤ b
  · have hs : Function.Surjective f := by
      intro y
      let p := Lagrange.interpolate (Finset.univ : Finset s) (Subtype.val : s → K) y
      have hi : Set.InjOn (Subtype.val : s → K) (Finset.univ : Finset s) :=
        Subtype.val_injective.injOn
      have hd : p ∈ degreeLT K b := by
        apply mem_degreeLT.mpr
        apply (Lagrange.degree_interpolate_lt _ hi).trans_le
        exact_mod_cast (show (Finset.univ : Finset s).card ≤ b by simpa using h)
      refine ⟨⟨p, hd⟩, ?_⟩
      funext x
      change p.eval x.val = y x
      exact Lagrange.eval_interpolate_at_node _ hi (Finset.mem_univ x)
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hsum
    omega
  · have hi : Function.Injective f := by
      apply (LinearMap.ker_eq_bot).mp
      rw [Submodule.eq_bot_iff]
      intro p hp
      apply Subtype.ext
      change (p : K[X]) = 0
      by_contra hn
      have hd := mem_degreeLT.mp p.property
      rw [← natDegree_lt_iff_degree_lt hn] at hd
      apply hn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p : K[X])
        (Subtype.val_injective : Function.Injective (Subtype.val : s → K)) ?_ ?_)
      · intro x
        exact congrFun (LinearMap.mem_ker.mp hp) x
      · rw [Fintype.card_coe]
        omega
    rw [LinearMap.finrank_range_of_inj hi, hdim] at hsum
    omega

theorem OMA.solution : type_of% @OMA.S_mo_332079.main := by
  classical
  intro K _ _ d s infinity
  let b := d + 1 - infinity.toNat
  have : FiniteDimensional K (degreeLT K b) :=
    FiniteDimensional.of_injective (degreeLTEquiv K b).toLinearMap
      (degreeLTEquiv K b).injective
  change Nat.card (Projectivization K ((OffLine d → K) × (evalPoints K s b).ker)) = _
  have hline : Nat.card (↥(evalPoints K s b).ker) =
      Nat.card K ^ (b - s.card) := by
    rw [Module.natCard_eq_pow_finrank (K := K), vanishingDimension]
  rw [Projectivization.card'', Nat.card_prod, Nat.card_fun, hline, ← pow_add]
  rw [show Nat.card (OffLine d) = (d + 1).choose 2 from Nat.card_eq_fintype_card.trans (countOffLine d)]
  dsimp only [b]
  rw [Nat.sub_sub, Nat.add_comm infinity.toNat s.card]
