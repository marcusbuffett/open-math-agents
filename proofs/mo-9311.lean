import OMAStatements.S_mo_9311
import Mathlib

open scoped BigOperators ContDiff
open OMA.S_mo_9311

theorem OMA.solution : type_of% @OMA.S_mo_9311.main := by
  classical
  intro m n x y B C data hB hC
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp [interpolate, hB.1, hC.1, mul_ite, Finset.sum_ite_eq']
  · unfold interpolate
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    exact contDiff_const.mul
      (((hB.2 i).1.comp contDiff_fst).mul ((hC.2 j).1.comp contDiff_snd))
  · intro i i' j j' hi hj
    choose b hb using fun k : Fin m => (hB.2 k).2 i i' hi
    choose c hc using fun l : Fin n => (hC.2 l).2 j j' hj
    refine ⟨fun r s => ∑ k, ∑ l, data k l * (b k r * c l s), ?_⟩
    intro u hu v hv
    simp only [interpolate, hb _ u hu, hc _ v hv]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ k : Fin m, ∑ l : Fin n, ∑ r : Fin 4, ∑ s : Fin 4,
          data k l * ((b k r * u ^ r.val) * (c l s * v ^ s.val))) =
          ∑ k : Fin m, ∑ r : Fin 4, ∑ l : Fin n, ∑ s : Fin 4,
            data k l * ((b k r * u ^ r.val) * (c l s * v ^ s.val)) := by
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin 4, ∑ s : Fin 4, ∑ k : Fin m, ∑ l : Fin n,
          (data k l * (b k r * c l s)) * (u ^ r.val * v ^ s.val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h (k : Fin m) :
            (∑ l : Fin n, ∑ s : Fin 4,
              data k l * ((b k r * u ^ r.val) * (c l s * v ^ s.val))) =
            ∑ s : Fin 4, ∑ l : Fin n,
              data k l * ((b k r * u ^ r.val) * (c l s * v ^ s.val)) := Finset.sum_comm
        simp_rw [h]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring
