import OMAStatements.S_mo_249489

open OMA.S_mo_249489
open scoped BigOperators

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_249489.main := by
  intro X E f l hl hf hs
  let u (x : X) (n : ℕ) := (f (E^[n + 1] x) / f (E^[n] x) - l) / l
  have hu (x : X) : Summable (fun n ↦ ‖u x n‖) := by
    simpa [u, norm_div, div_eq_mul_inv] using (hs x).mul_right (‖l‖⁻¹)
  have hstep (x : X) (n : ℕ) :
      1 + u x n = f (E^[n + 1] x) / (f (E^[n] x) * l) := by
    dsimp [u]
    field_simp [hl, hf]
    ring
  let ψ (x : X) := f x * ∏' n : ℕ, (1 + u x n)
  have hlim (x : X) : Tendsto (fun n : ℕ ↦ f (E^[n] x) / l ^ n)
      atTop (nhds (ψ x)) := by
    have hprod (n : ℕ) : f x * (∏ k ∈ Finset.range n, (1 + u x k)) =
        f (E^[n] x) / l ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, ← mul_assoc, ih, hstep, pow_succ]
        field_simp [hl, hf]
    simp_rw [← hprod]
    exact tendsto_const_nhds.mul (multipliable_one_add_of_summable (hu x)).tendsto_prod_tprod_nat
  refine ⟨ψ, fun x ↦ ⟨?_, hlim x⟩, ?_⟩
  · exact mul_ne_zero (hf x) (tprod_one_add_ne_zero_of_summable
      (fun n ↦ by simpa only [hstep] using div_ne_zero (hf _) (mul_ne_zero (hf _) hl)) (hu x))
  · intro x
    apply tendsto_nhds_unique (hlim (E x))
    have hshift := (hlim x).comp (tendsto_add_atTop_nat 1)
    have hmul := tendsto_const_nhds (x := l) |>.mul hshift
    convert hmul using 1
    ext n
    simp only [Function.comp_apply, Function.iterate_succ_apply, pow_succ]
    field_simp [hl]
