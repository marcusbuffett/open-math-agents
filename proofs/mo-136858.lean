import OMAStatements.S_mo_136858

open MvPolynomial OMA.S_mo_136858
open scoped MonomialOrder

theorem OMA.solution : type_of% @OMA.S_mo_136858.main := by
  classical
  intro σ k A _ _ _ v m s f helim
  let E : MvPolynomial σ k →ₐ[k] A := aeval v
  have reducePoly (p : MvPolynomial σ k) :
      ∃ r, E r = E p ∧ Reduced v m r ∧ m.degree r ≼[m] m.degree p := by
    let B := {b : MvPolynomial σ k | E b = 0 ∧ b ≠ 0}
    obtain ⟨g, r, hp, hdeg, hr⟩ := m.div_set (B := B)
      (fun b hb => isUnit_iff_ne_zero.mpr (m.leadingCoeff_ne_zero_iff.mpr hb.2)) p
    let q := Finsupp.linearCombination _ (fun b : B => b.val) g
    have hq : E q = 0 := by
      simp only [q, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
        map_sum, map_mul]
      exact Finset.sum_eq_zero (fun i _ => by simp [i.property.1])
    refine ⟨r, ?_, fun d hd b hb he => hr d hd b ⟨he, hb⟩, ?_⟩
    · rw [hp, map_add, hq, zero_add]
    · have hqp : m.degree q ≼[m] m.degree p := by
        dsimp [q]
        rw [Finsupp.linearCombination_apply]
        simp only [Finsupp.sum, smul_eq_mul]
        apply le_trans m.degree_sum_le
        apply Finset.sup_le
        intro i _
        simpa only [mul_comm (g i) i.val] using hdeg i
      have hsub : r = p - q := by
        change p = q + r at hp
        rw [hp]
        ring
      rw [hsub]
      exact m.degree_sub_le.trans (sup_le le_rfl hqp)
  have uniqueReduced {r t : MvPolynomial σ k} (hrt : E r = E t)
      (hr : Reduced v m r) (ht : Reduced v m t) : r = t := by
    by_contra hne
    have hnon : r - t ≠ 0 := sub_ne_zero.mpr hne
    have he : E (r - t) = 0 := by rw [map_sub, hrt, sub_self]
    let d := m.degree (r - t)
    have hd : d ∈ (r - t).support := m.degree_mem_support hnon
    by_cases hmem : d ∈ r.support
    · exact hr d hmem _ hnon he le_rfl
    · have htmem : d ∈ t.support := by
        rw [mem_support_iff] at hd ⊢
        rw [notMem_support_iff] at hmem
        simpa [coeff_sub, hmem] using hd
      exact ht d htmem _ hnon he le_rfl
  obtain ⟨r, hrEq, hr, _⟩ := reducePoly f
  refine ⟨r, ⟨hrEq, hr, ?_⟩, ?_⟩
  · have hmap : (supported k s).map E = Algebra.adjoin k (v '' s) := by
      rw [supported, AlgHom.map_adjoin, Set.image_image]
      simp [E]
    rw [← hmap]
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨t, htEq, ht, htDeg⟩ := reducePoly p
      have hrEqt : r = t := uniqueReduced (hrEq.trans (htEq.trans he).symm) hr ht
      have hpVars := mem_supported.mp hp
      have hDegSupp : (↑(m.degree p).support : Set σ) ⊆ s := by
        by_cases hp₀ : p = 0
        · simp [hp₀]
        · intro i hi
          exact hpVars ((mem_vars_iff_mem_support i).mpr ⟨_, m.degree_mem_support hp₀, hi⟩)
      rw [hrEqt]
      intro i hi
      obtain ⟨d, hd, hdi⟩ := (mem_vars_iff_mem_support i).mp hi
      exact helim d (m.degree p) ((m.le_degree hd).trans htDeg) hDegSupp hdi
    · intro h
      exact ⟨r, mem_supported.mpr h, hrEq⟩
  · intro t ht
    exact uniqueReduced (ht.1.trans hrEq.symm) ht.2.1 hr
