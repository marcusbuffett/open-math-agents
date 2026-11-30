import OMAStatements.S_mo_334531
import Mathlib

open OMA.S_mo_334531 MeasureTheory Set Filter
open scoped ENNReal Topology

private noncomputable def atom : ℕ → ℝ
  | 0 => 0
  | n + 1 => ((n : ℝ) + 1)⁻¹

private lemma atom_inj : Function.Injective atom := by
  intro m n h
  cases m with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      change (0 : ℝ) = ((n : ℝ) + 1)⁻¹ at h
      linarith
  | succ m =>
    cases n with
    | zero =>
      have hp : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      change ((m : ℝ) + 1)⁻¹ = (0 : ℝ) at h
      linarith
    | succ n =>
      simp only [atom, inv_inj, add_left_inj] at h
      exact congrArg Nat.succ (by exact_mod_cast h)

private lemma atom_mem (n : ℕ) : atom n ∈ Icc (0 : ℝ) 1 := by
  cases n with
  | zero => simp [atom]
  | succ n =>
    refine ⟨by simp only [atom]; positivity, ?_⟩
    simp only [atom]
    have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    simpa using (inv_le_inv₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by norm_num : (0 : ℝ) < 1)).mpr h

private lemma atom_limit : Tendsto atom atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

private lemma atom_embedding : MeasurableEmbedding atom := by
  refine ⟨atom_inj, measurable_of_countable _, fun s _ ↦ ?_⟩
  exact ((Set.to_countable s).image atom).measurableSet

theorem OMA.solution : type_of% @OMA.S_mo_334531.main := by
  classical
  constructor
  · have surj : Function.Surjective (fun x : ℝ ↦ x ^ (3 : ℕ)) := by
      intro y
      by_cases hy : 0 ≤ y
      · refine ⟨y ^ (1 / 3 : ℝ), ?_⟩
        change (y ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = y
        rw [← Real.rpow_mul_natCast hy, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
          Real.rpow_one]
      · refine ⟨-((-y) ^ (1 / 3 : ℝ)), ?_⟩
        change (-((-y) ^ (1 / 3 : ℝ))) ^ (3 : ℕ) = y
        rw [(by decide : Odd (3 : ℕ)).neg_pow, ← Real.rpow_mul_natCast (by linarith),
          show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one, neg_neg]
    let e := ((by decide : Odd (3 : ℕ)).strictMono_pow.orderIsoOfSurjective _ surj).toHomeomorph
    let f (x : ℝ) := x ^ (-(1 / 2) : ℝ)
    have hf0 : f 0 = 0 := Real.zero_rpow (by norm_num)
    refine ⟨e, by change (0 : ℝ) ^ (3 : ℕ) = 0; norm_num, f, ?_, ?_⟩
    · refine ⟨by unfold f; fun_prop, ?_⟩
      intro K hK
      obtain ⟨a, ha⟩ := hK.bddBelow
      obtain ⟨b, hb⟩ := hK.bddAbove
      have h : IntegrableOn f (uIcc a b) := by
        apply (intervalIntegrable_iff_integrableOn_Icc_of_le (min_le_max : min a b ≤ max a b)).mp
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      simpa [hf0] using h.mono_set (fun x hx ↦ Icc_subset_uIcc ⟨ha hx, hb hx⟩ : K ⊆ uIcc a b)
    · intro h
      have hc := h.2 (Icc 0 1) isCompact_Icc
      have hd : IntegrableOn (fun x : ℝ ↦ x ^ (-(3 / 2) : ℝ)) (Ioo 0 1) := by
        refine (hc.mono_set Ioo_subset_Icc_self).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
        change f x ^ (3 : ℕ) - f 0 ^ (3 : ℕ) = _
        rw [hf0, zero_pow (by decide), sub_zero, ← Real.rpow_mul_natCast hx.1.le]
        congr 1
        norm_num
      have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hd
      norm_num at this
  · let μ := Measure.map atom Measure.count
    let f : ℝ → ℝ := ({0} : Set ℝ).indicator (fun _ ↦ 1)
    have hf : Measurable f := measurable_const.indicator (measurableSet_singleton _)
    have hf0 : f 0 = 1 := by simp [f]
    have hf1 : f 1 = 0 := by simp [f]
    have hK : atom ⁻¹' Icc 0 1 = univ := eq_univ_of_forall atom_mem
    refine ⟨μ, Icc 0 1, f, atom_embedding.sigmaFinite_map, isCompact_Icc, ⟨hf, ?_⟩, ?_⟩
    · have hi : Integrable f μ := by
        apply atom_embedding.integrable_map_iff.mpr
        apply integrable_count_iff.mpr
        have he : (fun n ↦ ‖(f ∘ atom) n‖) = ({0} : Set ℕ).indicator (fun _ ↦ 1) := by
          funext n
          by_cases hn : n = 0
          · subst n
            simp [atom, hf0]
          · have hn' : atom n ≠ 0 := fun h ↦ hn (atom_inj (h.trans (show 0 = atom 0 from rfl)))
            simp [f, hn, hn']
        rw [he]
        apply summable_of_hasFiniteSupport
        exact (finite_singleton 0).subset (by intro n hn; by_contra h; exact hn (by simp [h]))
      simpa [hf1] using fun K (_ : IsCompact K) ↦ hi.integrableOn (s := K)
    · intro g hg hloc
      have hi := atom_embedding.integrableOn_map_iff.mp (hloc.2 (Icc 0 1) isCompact_Icc)
      rw [hK, integrableOn_univ, integrable_count_iff] at hi
      have ht := hi.tendsto_atTop_zero
      have ht' : Tendsto (fun n ↦ ‖g (atom n) - g 1‖) atTop (𝓝 ‖g 0 - g 1‖) :=
        ((hg.tendsto 0).comp atom_limit).sub_const _ |>.norm
      have heq : g 0 = g 1 := sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique ht' ht))
      have hdirac (n : ℕ) : Measure.dirac (atom n) ≤ μ.restrict (Icc 0 1) := by
        change _ ≤ (Measure.map atom Measure.count).restrict _
        rw [atom_embedding.restrict_map, hK, Measure.restrict_univ, ← Measure.map_dirac]
        exact Measure.map_mono (Measure.le_sum Measure.dirac n) atom_embedding.measurable
      have hb (n : ℕ) : ENNReal.ofReal |f (atom n) - g (atom n)| ≤
          ∫⁻ x in Icc 0 1, ENNReal.ofReal |f x - g x| ∂μ := by
        rw [← lintegral_dirac (atom n) (fun x ↦ ENNReal.ofReal |f x - g x|)]
        exact lintegral_mono' (hdirac n) le_rfl
      by_cases hg0 : g 0 ≤ 1 / 2
      · apply le_trans (ENNReal.ofReal_le_ofReal ?_) (hb 0)
        change 1 / 2 ≤ |f 0 - g 0|
        rw [hf0, abs_of_nonneg (by linarith)]
        linarith
      · apply le_trans (ENNReal.ofReal_le_ofReal ?_) (hb 1)
        have ha1 : atom 1 = 1 := by norm_num [atom]
        rw [ha1, hf1, ← heq, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
        linarith
