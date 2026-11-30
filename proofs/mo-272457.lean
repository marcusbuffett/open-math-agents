import OMAStatements.S_mo_272457
import Mathlib

open MeasureTheory InformationTheory ProbabilityTheory Filter
open scoped MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_272457.main := by
  intro P Q N _ _ _ d hd hN
  let code : ℤ → ℤ := fun x => x * d
  let decode : ℤ → ℤ := fun x => x / d
  let addPair : ℤ × ℤ → ℤ := fun z => z.1 + z.2
  let noisy : ℤ × ℤ → ℤ := fun z => code z.1 + z.2
  have hcode : Measurable code := measurable_of_countable _
  have hdecode : Measurable decode := measurable_of_countable _
  have hadd : Measurable addPair := measurable_of_countable _
  have hnoisy : Measurable noisy := measurable_of_countable _
  have noiseMap (M : Measure ℤ) [IsProbabilityMeasure M] :
      (M.map code).conv N = (M.prod N).map noisy := by
    change ((M.map code).prod N).map addPair = _
    have hp : (M.map code).prod N = (M.prod N).map (Prod.map code id) := by
      simpa only [Measure.map_id] using (Measure.map_prod_map M N hcode measurable_id)
    rw [hp, Measure.map_map hadd (hcode.prodMap measurable_id)]
    rfl
  have recover (M : Measure ℤ) [IsProbabilityMeasure M] :
      ((M.prod N).map noisy).map decode = M := by
    rw [Measure.map_map hdecode hnoisy]
    have hfst : (M.prod N).map Prod.fst = M := by simp
    refine Eq.trans (Measure.map_congr ?_) hfst
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hdecode.comp hnoisy) measurable_fst)).2
    exact Eventually.of_forall (fun x => hN.mono fun y hy => by
      change (x * d + y) / d = x
      rw [add_comm, Int.add_mul_ediv_right _ _ hd.ne', Int.ediv_eq_zero_of_lt hy.1 hy.2, zero_add])
  rw [noiseMap P, noiseMap Q]
  apply le_antisymm
  · calc
      _ ≤ klDiv (P.prod N) (Q.prod N) := klDiv_map_le _ _ hnoisy
      _ = _ := by
        rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]
  · calc
      klDiv P Q = klDiv (((P.prod N).map noisy).map decode)
          (((Q.prod N).map noisy).map decode) := by rw [recover P, recover Q]
      _ ≤ _ := klDiv_map_le _ _ hdecode
