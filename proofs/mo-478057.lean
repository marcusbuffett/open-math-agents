import OMAStatements.S_mo_478057
import Mathlib

open OMA.S_mo_478057

open scoped BigOperators
open MulAction

theorem OMA.solution : type_of% @OMA.S_mo_478057.main := by
  intro G _ _ H K
  classical
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  have hsum (L : Subgroup G) : mark L K = ∑ U ∈ Finset.Ici L, exactMark U K := by
    unfold mark exactMark
    rw [← Nat.cast_sum]
    congr 1
    have hc := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (G ⧸ K)) (Finset.Ici L) (stabilizer G)
    simpa only [Finset.mem_Ici] using hc.symm
  have he : dualMark H K = exactMark H K := by
    unfold dualMark
    exact (IncidenceAlgebra.moebius_inversion_top (fun L => exactMark L K)
      (fun L => mark L K) hsum H).symm
  refine ⟨he, ?_⟩
  rw [he]
  unfold exactMark
  have hstab (g : G) :
      stabilizer G (g : G ⧸ K) = K.map (MulAut.conj g).toMonoidHom := by
    rw [show (g : G ⧸ K) = g • ((1 : G) : G ⧸ K) by rw [MulAction.Quotient.smul_mk]; simp]
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_quotient]
  constructor
  · intro h
    have hn := Finset.card_pos.mp (show 0 < (Finset.univ.filter
      (fun x : G ⧸ K => stabilizer G x = H)).card by exact_mod_cast h)
    obtain ⟨x, hx⟩ := hn
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    exact ⟨g, (hstab g).symm.trans (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨g, hg⟩
    have hpos : 0 < (Finset.univ.filter (fun x : G ⧸ K => stabilizer G x = H)).card :=
      Finset.card_pos.mpr
        ⟨(g : G ⧸ K), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hstab g).trans hg⟩⟩
    exact_mod_cast hpos
