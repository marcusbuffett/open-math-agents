import OMAStatements.S_mo_408968

open Set MeasureTheory Filter Topology OMA.S_mo_408968
open scoped BigOperators ENNReal

private theorem areaSum {n : ℕ} {C : Set Plane} {P : Fin n → Set Plane}
    (hP : partition C P) (hf : volume C ≠ ∞) : (∑ i, area (P i)) = area C := by
  have hmeas (i : Fin n) : MeasurableSet (P i) := (hP.1 i).2
  have hsub (i : Fin n) : P i ⊆ C := hP.2.2 ▸ subset_iUnion _ _
  have hp (i : Fin n) : volume (P i) ≠ ∞ :=
    ne_top_of_le_ne_top hf (measure_mono (hsub i))
  have he : volume C = ∑ i, volume (P i) := by
    rw [← hP.2.2, measure_iUnion₀ hP.2.1 (fun i => (hmeas i).nullMeasurableSet), tsum_fintype]
  simp only [area, Measure.real, he, ENNReal.toReal_sum (fun i _ => hp i)]

private theorem rectangleArea (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    area (Ioc a b ×ˢ Icc c d) = (b - a) * (d - c) := by
  change ((volume : Measure ℝ).prod volume).real (Ioc a b ×ˢ Icc c d) = _
  rw [measureReal_prod_prod, Real.volume_real_Ioc_of_le hab,
    Real.volume_real_Icc_of_le hcd]

private theorem equalParts (C : Set Plane) (n : ℕ) (hC : Convex ℝ C) (hmC : MeasurableSet C)
    (hbd : Bornology.IsBounded C) (haC : 0 < area C) (hn : 0 < n) :
    ∃ P : Fin n → Set Plane, partition C P ∧ ∀ i, area (P i) = area C / n := by
  obtain ⟨R₀, hR₀⟩ := hbd.subset_closedBall (0 : Plane)
  let R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hbox (z : Plane) (hz : z ∈ C) : z.1 ∈ Ioc (-R) R ∧ z.2 ∈ Icc (-R) R := by
    have hb := hR₀ hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hb
    have hx := (le_max_left ‖z.1‖ ‖z.2‖).trans hb
    have hy := (le_max_right ‖z.1‖ ‖z.2‖).trans hb
    rw [Real.norm_eq_abs, abs_le] at hx hy
    have hbig : R₀ < R := by dsimp [R]; linarith [le_max_left R₀ 0]
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hfC : volume C ≠ ∞ := (hbd.measure_lt_top).ne
  let L (t : ℝ) := C ∩ Prod.fst ⁻¹' Iic t
  let H (s t : ℝ) := C ∩ Prod.fst ⁻¹' Ioc s t
  let F (t : ℝ) := area (L t)
  have hmL (t) : MeasurableSet (L t) := hmC.inter (measurable_fst measurableSet_Iic)
  have hfL (t) : volume (L t) ≠ ∞ := ne_top_of_le_ne_top hfC (measure_mono inter_subset_left)
  have hmono : Monotone F := fun _ _ h => measureReal_mono (inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.mpr h))) (hfL _)
  have hdiff (s t : ℝ) (hst : s ≤ t) : area (H s t) = F t - F s := by
    have he : H s t = L t \ L s := by
      ext z
      simp [H, L, and_assoc, and_left_comm]
      grind
    have hsub : L s ⊆ L t := inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.mpr hst))
    rw [he]
    exact measureReal_sdiff hsub (hmL s) (hfL t)
  have hLip (s t : ℝ) (hst : s ≤ t) : F t - F s ≤ 2 * R * (t - s) := by
    rw [← hdiff s t hst]
    have hsub : H s t ⊆ Ioc s t ×ˢ Icc (-R) R := fun z hz => ⟨hz.2, (hbox z hz.1).2⟩
    have hf : volume (Ioc s t ×ˢ Icc (-R) R) ≠ ∞ := by
      change ((volume : Measure ℝ).prod volume) (Ioc s t ×ˢ Icc (-R) R) ≠ ∞
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact (measureReal_mono hsub hf).trans_eq (by
      change area (Ioc s t ×ˢ Icc (-R) R) = _
      rw [rectangleArea s t (-R) R hst (by linarith)]
      ring)
  have hF : Continuous F := by
    apply (show LipschitzWith (Real.toNNReal (2 * R)) F from LipschitzWith.of_dist_le_mul fun s t => ?_).continuous
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (hmono h)), abs_of_nonpos (sub_nonpos.mpr h), neg_sub, neg_sub]
      exact hLip s t h
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmono h)), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hLip t s h
  have hstart : F (-R) = 0 := by
    have he : L (-R) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro z hz
      exact not_le_of_gt (hbox z hz.1).1.1 hz.2
    simp [F, he, area]
  have hend : F R = area C := by
    have he : L R = C := inter_eq_left.mpr fun z hz => (hbox z hz).1.2
    simp [F, he]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let q (i : Fin (n + 1)) : ℝ := (i.val : ℝ) * (area C / n)
  have hq (i : Fin (n + 1)) : ∃ t ∈ Icc (-R) R, F t = q i := by
    have hlo : 0 ≤ q i := by dsimp [q]; positivity
    have hup : q i ≤ area C := by
      have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      dsimp [q]
      rw [← mul_div_assoc, div_le_iff₀ hn']
      nlinarith [mul_le_mul_of_nonneg_right hi haC.le]
    apply intermediate_value_Icc (by linarith : -R ≤ R) hF.continuousOn
    exact ⟨hstart.symm ▸ hlo, hend.symm ▸ hup⟩
  choose v hv hval using hq
  let b (i : Fin (n + 1)) := if i.val = 0 then -R else if i.val = n then R else v i
  have hb0 : b 0 = -R := by simp [b]
  have hbn : b (Fin.last n) = R := by simp [b, hn.ne']
  have hbF (i : Fin (n + 1)) : F (b i) = q i := by
    dsimp [b]
    split_ifs with h h'
    · simp [hstart, q, h]
    · rw [hend]
      simp only [q, h']
      field_simp [hn'.ne']
    · exact hval i
  have hbInc : StrictMono b := by
    intro i j hij
    by_contra! h
    have H := hmono h
    rw [hbF, hbF] at H
    have hlt : (i.val : ℝ) < j.val := by exact_mod_cast hij
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hlt (div_pos haC hn'))) H
  let P (i : Fin n) := H (b i.castSucc) (b i.succ)
  have hbcover (z : Plane) (hz : z ∈ C) : ∃ i : Fin n, z.1 ∈ Ioc (b i.castSucc) (b i.succ) := by
    let A (k : ℕ) := ∃ i : Fin (n+1), i.val = k ∧ z.1 ≤ b i
    have hex : ∃ k : ℕ, A k := ⟨n, Fin.last n, rfl, hbn.symm ▸ (hbox z hz).1.2⟩
    obtain ⟨j,hj,hzj⟩ := Nat.find_spec hex
    have hjp : 0 < j.val := by
      by_contra! h
      have he : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
      rw [he, hb0] at hzj
      exact not_le_of_gt (hbox z hz).1.1 hzj
    let i : Fin n := ⟨j.val - 1, by omega⟩
    have hie : i.succ = j := Fin.ext (by dsimp [i]; omega)
    refine ⟨i, ⟨?_, by rwa [hie]⟩⟩
    by_contra! h
    have hlt : i.val < Nat.find hex := by dsimp [i]; omega
    exact Nat.find_min hex hlt ⟨i.castSucc, rfl, h⟩
  refine ⟨P, ⟨fun i => ⟨?_, hmC.inter (measurable_fst measurableSet_Ioc)⟩, ?_, ?_⟩, ?_⟩
  · exact hC.inter ((convex_Ioc _ _).is_linear_preimage
      (LinearMap.fst ℝ ℝ ℝ).isLinear)
  · intro i j hij
    apply Disjoint.aedisjoint
    rw [disjoint_left]
    intro z hzi hzj
    rcases lt_or_gt_of_ne hij with hh | hh
    · have ht : i.succ ≤ j.castSucc := by change i.val + 1 ≤ j.val; omega
      exact not_lt_of_ge (hzi.2.2.trans (hbInc.monotone ht)) hzj.2.1
    · have ht : j.succ ≤ i.castSucc := by change j.val + 1 ≤ i.val; omega
      exact not_lt_of_ge (hzj.2.2.trans (hbInc.monotone ht)) hzi.2.1
  · ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact hi.1
    · intro hz
      obtain ⟨i, hi⟩ := hbcover z hz
      exact mem_iUnion.mpr ⟨i, hz, hi⟩
  · intro i
    change area (H (b i.castSucc) (b i.succ)) = _
    rw [hdiff _ _ (hbInc.monotone (by change i.val ≤ i.val + 1; omega)), hbF, hbF]
    simp only [q, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_408968.main := by
  constructor
  · let C : Set Plane := Ioc 0 3 ×ˢ Icc 0 1
    let A : Set Plane := Ioc 0 (1/2) ×ˢ Icc 0 1
    let B : Set Plane := Ioc (1/2) 3 ×ˢ Icc 0 1
    let P : Fin 2 → Set Plane := fun i => if i = 0 then A else B
    have hP0 : P 0 = A := by simp [P]
    have hP1 : P 1 = B := by simp [P]
    have hca : area C = 3 := by rw [rectangleArea _ _ _ _ (by norm_num) (by norm_num)]; norm_num
    have ha : area A = 1/2 := by rw [rectangleArea _ _ _ _ (by norm_num) (by norm_num)]; norm_num
    have hb : area B = 5/2 := by rw [rectangleArea _ _ _ _ (by norm_num) (by norm_num)]; norm_num
    have hfin : volume C ≠ ∞ := by
      change ((volume : Measure ℝ).prod volume) (Ioc 0 3 ×ˢ Icc 0 1) ≠ ∞
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine ⟨C,P,(convex_Ioc _ _).prod (convex_Icc _ _), ⟨?_,?_,?_⟩,?_,?_⟩
    · intro i
      fin_cases i
      · change Convex ℝ (P 0) ∧ MeasurableSet (P 0)
        rw [hP0]
        exact ⟨(convex_Ioc _ _).prod (convex_Icc _ _), measurableSet_Ioc.prod measurableSet_Icc⟩
      · change Convex ℝ (P 1) ∧ MeasurableSet (P 1)
        rw [hP1]
        exact ⟨(convex_Ioc _ _).prod (convex_Icc _ _), measurableSet_Ioc.prod measurableSet_Icc⟩
    · intro i j hij
      have hAB : Disjoint A B := by
        rw [disjoint_left]
        intro z hza hzb
        exact not_lt_of_ge hza.1.2 hzb.1.1
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · change AEDisjoint volume (P 0) (P 1)
        rw [hP0, hP1]
        exact hAB.aedisjoint
      · change AEDisjoint volume (P 1) (P 0)
        rw [hP0, hP1]
        exact hAB.symm.aedisjoint
      · exact (hij rfl).elim
    · have hU : (⋃ i, P i) = A ∪ B := by
        ext z
        rw [mem_iUnion, mem_union]
        constructor
        · rintro ⟨i,hi⟩
          fin_cases i
          · exact Or.inl ((show P 0 = A from hP0) ▸ hi)
          · exact Or.inr ((show P 1 = B from hP1) ▸ hi)
        · rintro (h | h)
          · exact ⟨0, hP0.symm ▸ h⟩
          · exact ⟨1, hP1.symm ▸ h⟩
      rw [hU]
      ext z
      simp only [A,B,C,mem_union,mem_prod,mem_Ioc,mem_Icc]
      constructor
      · rintro (h | h)
        · exact ⟨⟨h.1.1, by linarith [h.1.2]⟩,h.2⟩
        · exact ⟨⟨by linarith [h.1.1],h.1.2⟩,h.2⟩
      · intro h
        by_cases H : z.1 ≤ 1/2
        · exact Or.inl ⟨⟨h.1.1,H⟩,h.2⟩
        · exact Or.inr ⟨⟨lt_of_not_ge H,h.1.2⟩,h.2⟩
    · intro Q hQ
      have hsum := areaSum hQ hfin
      rw [Fin.sum_univ_two, hca] at hsum
      have hlarge : 1 ≤ area (Q 0) ∨ 1 ≤ area (Q 1) := by
        by_contra! h
        linarith [h.1,h.2]
      rw [hP0,hP1,cappedArea,cappedArea,ha,hb]
      norm_num
      rcases hlarge with h | h
      · have he : cappedArea (Q 0) = 1 := min_eq_right h
        exact Or.inl he.ge
      · have he : cappedArea (Q 1) = 1 := min_eq_right h
        exact Or.inr he.ge
    · rw [hP0,hP1,cappedArea,cappedArea,ha,hb]
      norm_num
  · intro C n hC hmC hbd haC hn
    have hfin : volume C ≠ ∞ := (hbd.measure_lt_top).ne
    obtain ⟨Q,hQ,hQA⟩ := equalParts C n hC hmC hbd haC hn
    refine ⟨⟨Q,hQ,hQA⟩,fun P hP hopt i j => ?_⟩
    let a := area C / n
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha : (n : ℝ) * a = area C := by dsimp [a]; field_simp
    have hsum := areaSum hP hfin
    have hle := hopt Q hQ
    have hq : (∑ k, squaredArea (Q k)) = n * a ^ 2 := by
      simp [squaredArea, hQA, a]
    rw [hq] at hle
    have he : (∑ k : Fin n, (area (P k) - a) ^ 2) =
        (∑ k, squaredArea (P k)) - n * a ^ 2 := by
      calc
        _ = ∑ k : Fin n, (squaredArea (P k) - (2 * a) * area (P k) + a ^ 2) := by
          apply Finset.sum_congr rfl
          intro k _
          unfold squaredArea
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ha]
          ring
    have hz : (∑ k : Fin n, (area (P k) - a) ^ 2) = 0 := by
      apply le_antisymm
      · rw [he]
        linarith
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hall (k : Fin n) : area (P k) = a := by
      have hs := Finset.single_le_sum (f := fun k : Fin n => (area (P k) - a) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ k)
      rw [hz] at hs
      nlinarith [sq_nonneg (area (P k) - a)]
    simp [squaredArea, hall]
