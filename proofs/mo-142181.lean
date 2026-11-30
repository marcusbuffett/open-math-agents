import OMAStatements.S_mo_142181
import Mathlib

open MeasureTheory ProbabilityTheory Set OMA.S_mo_142181
open scoped ENNReal

private theorem noCommonBound {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0∞)
    (G : Ω → SimpleGraph (Fin n)) (hG : BinomialLaw μ p G) (u v : Fin n) (huv : u ≠ v) :
    μ {ω | ∀ w, ¬ ((G ω).Adj u w ∧ (G ω).Adj v w)} = (1 - p * p) ^ (n - 2) := by
  classical
  let s : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hne (w : s) : (w : Fin n) ≠ u ∧ (w : Fin n) ≠ v := by
    have hw : (w : Fin n) ∈ s := w.property
    simpa only [s, Finset.mem_erase, Finset.mem_univ, true_and, and_comm] using hw
  let F : s × Bool → Sym2 (Fin n) := fun (w, b) ↦ s((if b then u else v), (w : Fin n))
  have hFinj : Function.Injective F := by
    rintro ⟨w, b⟩ ⟨z, c⟩ h
    have hw := hne w
    have hz := hne z
    cases b <;> cases c <;>
      simp only [F, Bool.false_eq_true, if_false, if_true, Sym2.eq_iff] at h <;>
      grind [Subtype.ext_iff]
  let A := fun t : s × Bool ↦ edgeEvent G (F t)
  let W := fun w : s ↦ A (w, false) ∩ A (w, true)
  have hA : iIndepSet A μ := hG.2.1.precomp (g := F) hFinj
  have hAp (w : s) (b : Bool) : μ (A (w, b)) = p := by
    apply hG.2.2
    have hw := hne w
    cases b <;> simp [F, Sym2.mk_isDiag_iff, Ne.symm hw.1, Ne.symm hw.2]
  have hWm (w : s) : MeasurableSet (W w) := (hG.1 _).inter (hG.1 _)
  have hW (t : Finset s) : μ (⋂ w ∈ t, W w) = ∏ _w ∈ t, p * p := by
    have heq : (⋂ w ∈ t, W w) = ⋂ j ∈ t ×ˢ (Finset.univ : Finset Bool), A j := by
      ext ω
      simp only [mem_iInter, Finset.mem_product, Finset.mem_univ, and_true, Prod.forall, W,
        mem_inter_iff, Bool.forall_bool]
      aesop
    rw [heq, hA.meas_biInter, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro w _
    simp [hAp, pow_two]
  have hiW : iIndepSet W μ := (iIndepSet_iff_meas_biInter hWm).mpr fun t ↦ by
    have hsingle (w : s) : μ (W w) = p * p := by simpa using hW {w}
    simpa only [hsingle] using hW t
  have hr : μ (⋂ w : s, (W w)ᶜ) = (1 - p * p) ^ s.card := by
    have hcomp (w : s) : μ ((W w)ᶜ) = 1 - p * p := by
      have hsingle : μ (W w) = p * p := by simpa using hW {w}
      rw [measure_compl (hWm w) (measure_ne_top μ _), measure_univ, hsingle]
    have hind := (iIndepSet_iff W μ).mp hiW Finset.univ
      (f := fun w ↦ (W w)ᶜ) (fun w _ ↦
        (MeasurableSpace.measurableSet_generateFrom (by simp)).compl)
    simpa [hcomp] using hind
  have heq : {ω | ∀ w, ¬ ((G ω).Adj u w ∧ (G ω).Adj v w)} = ⋂ w : s, (W w)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, W, A, F, mem_inter_iff, edgeEvent,
      Bool.false_eq_true, if_false, if_true, SimpleGraph.mem_edgeSet]
    constructor
    · intro h w hh
      exact h w ⟨hh.2, hh.1⟩
    · intro h w hw
      have hwu : w ≠ u := fun he ↦ (G ω).ne_of_adj hw.1 he.symm
      have hwv : w ≠ v := fun he ↦ (G ω).ne_of_adj hw.2 he.symm
      exact h ⟨w, by simp [s, hwu, hwv]⟩ ⟨hw.2, hw.1⟩
  rw [heq, hr]
  have hv : v ∈ Finset.univ.erase u := by simp [Ne.symm huv]
  simp [s, Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u), Nat.sub_sub]

private def bad {n : ℕ} {Ω : Type} (G : Ω → SimpleGraph (Fin n)) : Set Ω :=
  {ω | ∃ u v, u ≠ v ∧ ∀ w, ¬ ((G ω).Adj u w ∧ (G ω).Adj v w)}

private theorem badBound {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0∞)
    (G : Ω → SimpleGraph (Fin n)) (hG : BinomialLaw μ p G) :
    μ (bad G) ≤ (n : ℝ≥0∞) ^ 2 * (1 - p * p) ^ (n - 2) := by
  let S := fun u v : Fin n ↦ {ω | u ≠ v ∧ ∀ w, ¬ ((G ω).Adj u w ∧ (G ω).Adj v w)}
  have hpair (u v : Fin n) : μ (S u v) ≤ (1 - p * p) ^ (n - 2) := by
    by_cases h : u = v
    · subst v
      simp [S]
    · simpa [S, h] using (noCommonBound μ p G hG u v h).le
  have heq : bad G = ⋃ u, ⋃ v, S u v := by ext ω; simp [bad, S]
  rw [heq]
  calc
    _ ≤ ∑' u, μ (⋃ v, S u v) := measure_iUnion_le _
    _ ≤ ∑' u : Fin n, ∑' v : Fin n, (1 - p * p) ^ (n - 2) := by
      apply ENNReal.tsum_le_tsum
      intro u
      exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (hpair u))
    _ = _ := by simp [tsum_fintype, pow_two, mul_assoc]

private theorem edist_le_two {n : ℕ} {Ω : Type} {G : Ω → SimpleGraph (Fin n)}
    {ω : Ω} (h : ω ∉ bad G) (u v : Fin n) : (G ω).edist u v ≤ 2 := by
  classical
  by_cases huv : u = v
  · simp [huv]
  · have hw : ∃ w, (G ω).Adj u w ∧ (G ω).Adj v w := by
      by_contra! hn
      exact h ⟨u, v, huv, fun w hw ↦ hn w hw.1 hw.2⟩
    obtain ⟨w, huw, hvw⟩ := hw
    simpa using (G ω).edist_le (.cons huw (.cons hvw.symm .nil))

theorem OMA.solution : type_of% @OMA.S_mo_142181.main := by
  intro n Ω _ μ _ p G H _ hG hH
  classical
  have hsubset : {ω | ¬ GoodPair (G ω) (H ω)} ⊆ bad G ∪ bad H := by
    intro ω hω
    by_contra! hb
    have hg : ω ∉ bad G := fun h ↦ hb (Or.inl h)
    have hh : ω ∉ bad H := fun h ↦ hb (Or.inr h)
    apply hω
    intro u v
    have h1 := edist_le_two hg u v
    have h2 := edist_le_two hh u v
    by_cases huv : u = v
    · subst v
      simp
    · have twice (K : SimpleGraph (Fin n)) : (2 : ℕ∞) ≤ 2 * K.edist u v := by
        have hk : (1 : ℕ∞) ≤ K.edist u v := Order.one_le_iff_pos.mpr (K.edist_pos_of_ne huv)
        have hmul : 2 * (1 : ℕ∞) ≤ 2 * K.edist u v :=
          (ENat.mul_le_mul_left_iff (by norm_num) (by simp)).mpr hk
        simpa only [mul_one] using hmul
      exact ⟨h1, h2, h1.trans (twice (H ω)), h2.trans (twice (G ω))⟩
  apply (measure_mono hsubset).trans
  calc
    _ ≤ μ (bad G) + μ (bad H) := measure_union_le _ _
    _ ≤ _ := by
      rw [mul_assoc, two_mul]
      exact add_le_add (badBound μ p G hG) (badBound μ p H hH)
