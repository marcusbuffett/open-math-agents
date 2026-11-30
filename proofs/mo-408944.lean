import OMAStatements.S_mo_408944

open OMA.S_mo_408944
open scoped BigOperators

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_408944.main := by
  classical
  intro V E _ _ _ G _ src dst hG hAdj _ hBalance H N
  have : Nonempty V := hG.nonempty
  let out (v : V) := #{e : E | src e = v}
  obtain ⟨v, _, hv⟩ := exists_max_image (univ : Finset V) out univ_nonempty
  let S : Set V := {v}
  have : Nonempty S := ⟨⟨v, rfl⟩⟩
  have : Subsingleton S := ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩
  refine ⟨S, SimpleGraph.Connected.of_subsingleton, ?_⟩
  have hcut : {e : E | src e ∈ S ∧ dst e ∉ S} = {e : E | src e = v} := by
    ext e
    simp only [S, Set.mem_singleton_iff]
    refine ⟨And.left, fun hs => ⟨hs, ?_⟩⟩
    intro ht
    have he := hAdj e
    rw [hs, ht] at he
    exact he.ne rfl
  rw [show Nat.card {e : E // src e ∈ S ∧ dst e ∉ S} = out v from by
    calc
      _ = Nat.card {e : E // src e = v} :=
        congrArg (fun T : Set E => Nat.card ↥T) hcut
      _ = out v := by simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, out]]
  change N ≤ 2 * #H * out v
  calc
    N ≤ ∑ w ∈ H, (out v + out v) := by
      apply sum_le_sum
      intro w _
      rw [← hBalance w]
      exact Nat.add_le_add (hv w (mem_univ _)) (hv w (mem_univ _))
    _ = 2 * #H * out v := by simp [two_mul, Nat.mul_add, Nat.add_mul]
