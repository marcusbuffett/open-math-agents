import OMAStatements.S_mo_408624
import Mathlib

open MeasureTheory OMA.S_mo_408624

theorem OMA.solution : type_of% @OMA.S_mo_408624.main := by
  intro Ω _ dx n stat carrier theta psi hstat hcarrier
  let w := fun x => ENNReal.ofReal (Real.exp (carrier x))
  have hw : Measurable w := by fun_prop
  have ht : Measurable (tilt theta psi) := by unfold tilt; fun_prop
  constructor
  · intro S hS
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS)]
  · have hfactor : (fun x =>
        ENNReal.ofReal (Real.exp ((∑ i, theta i * stat x i) + carrier x - psi))) =
          w * (tilt theta psi ∘ stat) := by
      funext x
      change ENNReal.ofReal (Real.exp ((∑ i, theta i * stat x i) + carrier x - psi)) =
        ENNReal.ofReal (Real.exp (carrier x)) *
          ENNReal.ofReal (Real.exp ((∑ i, theta i * stat x i) - psi))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    rw [hfactor, withDensity_mul₀ hw.aemeasurable (ht.comp hstat).aemeasurable]
    ext S hS
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS), withDensity_apply _ hS,
      setLIntegral_map hS ht hstat]
    rfl
