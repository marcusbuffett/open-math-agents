import OMAStatements.S_mo_283411
import Mathlib

open OMA.S_mo_283411

theorem OMA.solution : type_of% @OMA.S_mo_283411.main := by
  classical
  intro C Q _ step edge region start hforward hback htermination
  have hacc : Acc (fun a b => step b a) start := by
    by_contra h
    exact htermination (not_acc_iff_exists_descending_chain.mp h)
  have hregion (c : C) (hc : Acc (fun a b => step b a) c) :
      Acc (fun p q => edge q p) (region c) := by
    induction hc with
    | intro c _ ih =>
      constructor
      intro q hq
      obtain ⟨d, hcd, hd⟩ := hback c q hq
      exact hd ▸ ih d hcd
  let := Fintype.ofFinite Q
  have hbound (q : Q) (hq : Acc (fun p q => edge q p) q) :
      ∃ B : ℕ, ∀ n, HasTrace edge q n → n ≤ B := by
    induction hq with
    | intro q _ ih =>
      have hsuccessor (p : Q) :
          ∃ B : ℕ, ∀ n, edge q p → HasTrace edge p n → n ≤ B := by
        by_cases hp : edge q p
        · obtain ⟨B, hB⟩ := ih p hp
          exact ⟨B, fun n _ hn => hB n hn⟩
        · exact ⟨0, fun _ h => (hp h).elim⟩
      choose B hB using hsuccessor
      refine ⟨Finset.univ.sup B + 1, ?_⟩
      intro n hn
      cases hn with
      | zero => omega
      | next hqp hp =>
        exact Nat.succ_le_succ ((hB _ _ hqp hp).trans (Finset.le_sup (Finset.mem_univ _)))
  have hmap {c : C} {n : ℕ} (h : HasTrace step c n) : HasTrace edge (region c) n := by
    induction h with
    | zero => constructor
    | next hcd _ ih => exact HasTrace.next (hforward _ _ hcd) ih
  obtain ⟨B, hB⟩ := hbound (region start) (hregion start hacc)
  refine ⟨Nat.findGreatest (HasTrace step start) B,
    Nat.findGreatest_spec (Nat.zero_le B) (HasTrace.zero start), ?_⟩
  exact fun m hm => Nat.le_findGreatest (hB m (hmap hm)) hm
