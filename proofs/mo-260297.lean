import OMAStatements.S_mo_260297
import Mathlib

open Set Filter MeasureTheory MeasureTheory.Measure Topology Metric
open scoped ENNReal NNReal
open scoped Function

private noncomputable def coord (n : ℕ) : ℝ := (1 / 2) ^ n

private def slice (c : ℝ) : Set (ℝ × ℝ) := {c} ×ˢ Icc 0 1

private theorem sliceMass (c : ℝ) : hausdorffMeasure 1 (slice c) = 1 := by
  let f (t : ℝ) := (c, t)
  have h : Isometry f := by
    intro x y
    simp [f, Prod.edist_eq]
  have hset : f '' Icc 0 1 = slice c := by
    ext ⟨x, y⟩
    simp [f, slice, and_comm, eq_comm]
  rw [← hset, h.hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]
  simp [Real.volume_Icc]

theorem OMA.solution : type_of% @OMA.S_mo_260297.main := by
  constructor
  · intro X _ _ _ α K C m r U hr hd hcov hcost
    refine (hausdorffMeasure_le_liminf_sum (α : ℝ) K r hr U
      (Eventually.of_forall hd) (Eventually.of_forall hcov)).trans ?_
    apply liminf_le_of_frequently_le'
    refine (Eventually.of_forall fun n => ?_).frequently
    calc
      ∑ i : Fin (m n), ediam (U n i) ^ (α : ℝ) ≤
          ∑ _i : Fin (m n), r n ^ (α : ℝ) :=
        Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hd n i) α.coe_nonneg
      _ = (m n : ℝ≥0∞) * r n ^ (α : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ C := hcost n
  · let A := insert (0 : ℝ) (range coord)
    let K := A ×ˢ Icc (0 : ℝ) 1
    have hlim : Tendsto coord atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)
    have hcompact : IsCompact K := hlim.isCompact_insert_range.prod isCompact_Icc
    have hsub (n : ℕ) : slice (coord n) ⊆ K := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [mem_singleton_iff] at hx
      exact ⟨mem_insert_of_mem _ ⟨n, hx.symm⟩, hy⟩
    have hinj : Function.Injective coord := by
      exact (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).injective
    have hdis : Pairwise (Disjoint on fun n : ℕ => slice (coord n)) := by
      intro m n hmn
      refine disjoint_left.mpr ?_
      rintro ⟨x, y⟩ ⟨hm, _⟩ ⟨hn, _⟩
      exact hmn (hinj ((mem_singleton_iff.mp hm).symm.trans (mem_singleton_iff.mp hn)))
    have hμ : hausdorffMeasure 1 K = ⊤ := by
      apply top_unique
      calc
        ⊤ = ∑' _n : ℕ, (1 : ℝ≥0∞) := by simp
        _ = hausdorffMeasure 1 (⋃ n, slice (coord n)) := by
          rw [measure_iUnion hdis]
          · simp only [sliceMass]
          · intro n
            exact (isClosed_singleton.prod isClosed_Icc).measurableSet
        _ ≤ hausdorffMeasure 1 K := measure_mono (iUnion_subset hsub)
    refine ⟨K, hcompact, le_antisymm ?_ ?_, hμ⟩
    · have hdecomp : K = ⋃ x ∈ A, slice x := by
        ext ⟨x, y⟩
        simp [K, slice, and_left_comm]
      have hcount : A.Countable := (countable_range coord).insert _
      rw [hdecomp, dimH_bUnion hcount]
      refine iSup_le fun x => iSup_le fun _ => ?_
      exact dimH_le_of_hausdorffMeasure_ne_top (by simpa only [NNReal.coe_one, sliceMass]
        using (ENNReal.one_ne_top : (1 : ℝ≥0∞) ≠ ⊤))
    · have h := le_dimH_of_hausdorffMeasure_eq_top (d := 1) (s := K)
      simpa using h (by simpa using hμ)
