import OMAStatements.S_mo_311727
import Mathlib

open OMA.S_mo_311727

open Set Filter MeasureTheory Topology

theorem OMA.solution : type_of% @OMA.S_mo_311727.main := by
  let coords : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv with
      norm_map' := by
        intro x
        change ‖x (default : Fin 1)‖ = ‖x‖
        rw [PiLp.norm_eq_of_L2]
        simp [Real.sqrt_sq_eq_abs] }
  let plane := e.toAffineIsometryEquiv.toAffineIsometry
  let B := Icc (0 : ℝ) 1
  let E := ⋃ r : ℕ, decimalGrid coords r ∩ B
  have he (x : ℝ) (i : Fin 1) : coords x i = x := rfl
  have hB : convexHull ℝ (↑({0, 1} : Finset ℝ) : Set ℝ) = B := by
    simp [B, convexHull_pair, segment_eq_Icc]
  have hGrid0 (r : ℕ) : (0 : ℝ) ∈ decimalGrid coords r := fun i => ⟨0, by simp [he]⟩
  have hGrid1 (r : ℕ) : (1 : ℝ) ∈ decimalGrid coords r := by
    intro i
    refine ⟨(10 : ℤ) ^ r, ?_⟩
    rw [he]
    push_cast
    exact (div_self (by positivity : (10 : ℝ) ^ r ≠ 0)).symm
  have hf (r : ℕ) : (decimalGrid coords r ∩ B).Finite := by
    refine (finite_Icc (0 : ℤ) (10 ^ r)).image (fun a : ℤ => (a : ℝ) / 10 ^ r) |>.subset ?_
    intro x hx
    obtain ⟨a, ha⟩ := hx.1 0
    rw [he] at ha
    have hp : (0 : ℝ) < 10 ^ r := by positivity
    have hxa : 0 ≤ (a : ℝ) ∧ (a : ℝ) ≤ (10 : ℝ) ^ r := by
      constructor
      · have hh := hx.2.1
        rwa [ha, le_div_iff₀ hp, zero_mul] at hh
      · have hh := hx.2.2
        rwa [ha, div_le_iff₀ hp, one_mul] at hh
    refine ⟨a, ⟨?_, ?_⟩, ha.symm⟩
    · exact_mod_cast hxa.1
    · exact_mod_cast hxa.2
  have hne (r : ℕ) : (decimalGrid coords r ∩ B).Nonempty :=
    ⟨0, hGrid0 r, by norm_num [B]⟩
  have hEc : E.Countable := countable_iUnion fun r => (hf r).countable
  refine ⟨1, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, coords, 1, plane, {0, 1}, E, 1, ?_⟩
  dsimp only
  rw [hB]
  have hP : range plane = univ := e.surjective.range_eq
  rw [hP]
  refine ⟨?_, subset_univ _, ?_, fun r => ⟨hf r, hne r⟩, ?_, hEc.measurableSet, ?_, ?_⟩
  · exact fun r => ⟨0, ⟨mem_univ _, hGrid0 r⟩, 1, ⟨mem_univ _, hGrid1 r⟩, zero_ne_one⟩
  · refine ⟨e.symm (1 / 2), mem_interior_iff_mem_nhds.mpr ?_⟩
    apply e.continuous.continuousAt.preimage_mem_nhds
    rw [e.apply_symm_apply]
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  · exact iUnion_subset fun _ => inter_subset_right
  · refine tendsto_const_nhds.congr fun r => ?_
    have hi : decimalGrid coords r ∩ E = decimalGrid coords r ∩ B := by
      refine Subset.antisymm (inter_subset_inter_right _ (iUnion_subset fun _ => inter_subset_right)) ?_
      intro x hx
      exact ⟨hx.1, mem_iUnion.mpr ⟨r, hx⟩⟩
    have hpos : 0 < (decimalGrid coords r ∩ B).ncard := (hne r).ncard_pos (hf r)
    simp [gridMass, hi, Nat.ne_of_gt hpos]
  · have hnull : volume (plane ⁻¹' E) = 0 := (hEc.preimage e.injective).measure_zero _
    simp [hnull]
