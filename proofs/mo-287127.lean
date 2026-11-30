import OMAStatements.S_mo_287127
import Mathlib

open OMA.S_mo_287127

open Filter Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_287127.main := by
  classical
  intro hT2
  letI := hT2
  let left : ℂ → GluedLine := fun z => Quot.mk _ (.inl z)
  let right : ℂ → GluedLine := fun z => Quot.mk _ (.inr (z : OnePoint ℂ))
  have hl : Continuous left := continuous_quot_mk.comp continuous_inl
  have hr : Continuous right :=
    continuous_quot_mk.comp (continuous_inr.comp OnePoint.continuous_coe)
  have hx : (1 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨zero_le_one, le_rfl⟩
  letI : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hReal : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioo 0 1))
  have he : left 1 = right 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq (hl.continuousAt.tendsto.comp hReal)
      (hr.continuousAt.tendsto.comp hReal) ?_
    filter_upwards [eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioo 0 1)] with t ht
    exact Quot.sound (.identify (t : ℂ) (by
      simpa [Complex.norm_real, abs_of_pos ht.1] using ht.2))
  let mark : ℂ ⊕ OnePoint ℂ → Bool
    | .inl _ => false
    | .inr p => decide (p = ((1 : ℂ) : OnePoint ℂ))
  let separated : GluedLine → Bool := Quot.lift mark (by
    rintro _ _ ⟨z, hz⟩
    change false = decide ((z : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ))
    have hz' : z ≠ 1 := by
      rintro rfl
      simpa using hz
    simp [OnePoint.coe_injective.ne hz'])
  have h := congrArg separated he
  change false = decide (((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)) at h
  simp at h
