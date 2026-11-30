import OMAStatements.S_arxiv_2506_22672

namespace OMA.S_arxiv_2506_22672

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma curvature_diagonal_nonneg {F : Flag (V := V)} (hG : GriffithsSemipositive F)
    {a b : V} (ha : a ∈ F.positive) (hb : b ∈ F.positive) :
    0 ≤ (F.curvature a a b b).re := by
  classical
  have h := hG (fun x => if x = a then 1 else 0) (fun x => if x = b then 1 else 0)
  simpa [mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, ha, hb] using h

private lemma difference_root {F : Flag (V := V)} (hK : QuasiKahler F)
    (hG : GriffithsSemipositive F) {a b : V}
    (ha : a ∈ F.positive) (hb : b ∈ F.positive)
    (hs : a + b ∈ F.roots) (hz : F.centralWeight (a + b) ≠ 0) :
    a - b ∈ F.roots := by
  by_contra h
  have hc := curvature_diagonal_nonneg hG ha hb
  rw [F.curvature_eq a ha b hb hs hz h] at hc
  have ham := F.metric_pos a (F.positive_roots a ha).1 (F.positive_roots a ha).2
  have hbm := F.metric_pos b (F.positive_roots b hb).1 (F.positive_roots b hb).2
  have hm := F.metric_pos (a + b) hs hz
  have hbr := F.bracket_pos a ha b hb hs hz
  have hgap : diagonalFactor F.positive F.metric a b < 1 := by
    unfold diagonalFactor
    split_ifs with hpos
    · rw [div_lt_one hm, hK a ha b hb hpos]
      linarith
    · norm_num
  have hneg : (diagonalFactor F.positive F.metric a b - 1) *
      F.bracketSquare a b * F.metric b < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hgap) hbr) hbm
  exact (not_lt_of_ge hc) hneg

private lemma sum_of_differences {a b c : V} (h : a + b + c = 0) :
    lengthSquared (a - b) + lengthSquared (b - c) + lengthSquared (c - a) =
      3 * (lengthSquared a + lengthSquared b + lengthSquared c) := by
  have hs : lengthSquared (a + b + c) = 0 := by rw [h]; simp [lengthSquared]
  simp only [lengthSquared, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at *
  linarith

private lemma doubled_difference {a b : V} {L : ℝ}
    (ha : lengthSquared a = L) (hb : lengthSquared b = L)
    (hab : lengthSquared (a + b) = L) :
    lengthSquared (a - b - b) = 7 * L := by
  simp only [lengthSquared, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at *
  linarith

private lemma weight_ne_of_tangent_sum {F : Flag (V := V)} {a b c : V}
    (h : a + b + c = 0) (hc : c ∈ F.positive) :
    F.centralWeight (a + b) ≠ 0 := by
  have he : a + b = -c := eq_neg_of_add_eq_zero_left h
  rw [he, map_neg, neg_ne_zero]
  exact (F.positive_roots c hc).2

private lemma sum_roots {F : Flag (V := V)} {a b c : V}
    (h : a + b + c = 0) (hc : c ∈ F.positive) : a + b ∈ F.roots := by
  have he : a + b = -c := eq_neg_of_add_eq_zero_left h
  exact he ▸ F.roots_neg c (F.positive_roots c hc).1

private lemma no_positive_long_difference {F : Flag (V := V)} (hK : QuasiKahler F)
    (hG : GriffithsSemipositive F) {a b : V}
    (ha : a ∈ F.positive) (hb : b ∈ F.positive)
    (hda : lengthSquared a = F.shortLengthSquared)
    (hdb : lengthSquared b = F.shortLengthSquared)
    (hds : lengthSquared (a + b) = F.shortLengthSquared) :
    a - b ∉ F.positive := by
  intro hd
  have he : (a - b) + b = a := sub_add_cancel a b
  have hr := difference_root hK hG hd hb
    (he.symm ▸ (F.positive_roots a ha).1) (he.symm ▸ (F.positive_roots a ha).2)
  have hupper := (F.root_bounds _ hr).2
  rw [doubled_difference hda hdb hds] at hupper
  linarith [F.short_pos]

private lemma same_weight {F : Flag (V := V)} (hK : QuasiKahler F)
    (hG : GriffithsSemipositive F) {a b : V}
    (ha : a ∈ F.positive) (hb : b ∈ F.positive) (hr : a - b ∈ F.roots)
    (hda : lengthSquared a = F.shortLengthSquared)
    (hdb : lengthSquared b = F.shortLengthSquared)
    (hds : lengthSquared (a + b) = F.shortLengthSquared) :
    F.centralWeight a = F.centralWeight b := by
  by_contra h
  have hz : F.centralWeight (a - b) ≠ 0 := by simpa [map_sub, sub_ne_zero] using h
  rcases F.orientation (a - b) hr hz with hp | hp
  · exact no_positive_long_difference hK hG ha hb hda hdb hds hp
  · rw [neg_sub] at hp
    exact no_positive_long_difference hK hG hb ha hdb hda (by rwa [add_comm]) hp

private lemma no_triangle {F : Flag (V := V)} (hK : QuasiKahler F)
    (hG : GriffithsSemipositive F) {a b c : V}
    (ha : a ∈ F.positive) (hb : b ∈ F.positive) (hc : c ∈ F.positive)
    (h : a + b + c = 0) : False := by
  have hbc : b + c + a = 0 := by
    calc b + c + a = a + b + c := by abel
         _ = 0 := h
  have hca : c + a + b = 0 := by
    calc c + a + b = a + b + c := by abel
         _ = 0 := h
  have habR := difference_root hK hG ha hb (sum_roots h hc) (weight_ne_of_tangent_sum h hc)
  have hbcR := difference_root hK hG hb hc (sum_roots hbc ha) (weight_ne_of_tangent_sum hbc ha)
  have hcaR := difference_root hK hG hc ha (sum_roots hca hb) (weight_ne_of_tangent_sum hca hb)
  have hsum := sum_of_differences h
  have ha' := (F.root_bounds a (F.positive_roots a ha).1).1
  have hb' := (F.root_bounds b (F.positive_roots b hb).1).1
  have hc' := (F.root_bounds c (F.positive_roots c hc).1).1
  have hab' := (F.root_bounds _ habR).2
  have hbc' := (F.root_bounds _ hbcR).2
  have hca' := (F.root_bounds _ hcaR).2
  have hea : lengthSquared a = F.shortLengthSquared := by linarith
  have heb : lengthSquared b = F.shortLengthSquared := by linarith
  have hec : lengthSquared c = F.shortLengthSquared := by linarith
  have handb : lengthSquared (a + b) = F.shortLengthSquared := by
    rw [eq_neg_of_add_eq_zero_left h, lengthSquared, inner_neg_left, inner_neg_right, neg_neg]
    exact hec
  have bandc : lengthSquared (b + c) = F.shortLengthSquared := by
    rw [eq_neg_of_add_eq_zero_left hbc, lengthSquared, inner_neg_left, inner_neg_right, neg_neg]
    exact hea
  have h₁ := same_weight hK hG ha hb habR hea heb handb
  have h₂ := same_weight hK hG hb hc hbcR heb hec bandc
  have h₃ := congrArg F.centralWeight h
  simp only [map_add, map_zero] at h₃
  exact (F.positive_roots c hc).2 (by linarith)

end OMA.S_arxiv_2506_22672

open OMA.S_arxiv_2506_22672 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22672.main := by
  intro V _ _ F hK hG a ha b hb hs hz
  rcases F.orientation (a + b) hs hz with hp | hp
  · exact hp
  · exact False.elim (no_triangle hK hG ha hb hp (add_neg_cancel (a + b)))
