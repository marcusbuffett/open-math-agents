import OMAStatements.S_arxiv_2609_31689

open Polynomial Finset
open OMA.S_arxiv_2609_31689

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31689.main := by
  intro m hm z _ hunit
  classical
  let N := 2 * m + 2
  let p : ℂ[X] := ∏ j, (X - C (z j))
  let e (k : ℕ) : ℂ := ∑ s ∈ (univ : Finset (Fin N)).powersetCard k, ∏ j ∈ s, z j
  let power (k : ℕ) : ℂ := ∑ j, z j ^ k
  let φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval z
  have heval (k : ℕ) : φ (MvPolynomial.esymm (Fin N) ℂ k) = e k := by
    simp [φ, e, MvPolynomial.esymm]
  have hpval (k : ℕ) : φ (MvPolynomial.psum (Fin N) ℂ k) = power k := by
    simp [φ, power, MvPolynomial.psum]
    rfl
  have hnewton (k : ℕ) :
      (k : ℂ) * e k = (-1) ^ (k + 1) *
        ∑ a ∈ (antidiagonal k).filter (fun a => a.1 < k),
          (-1) ^ a.1 * e a.1 * power a.2 := by
    have h := congrArg φ (MvPolynomial.mul_esymm_eq_sum (Fin N) ℂ k)
    simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, heval, hpval] using h
  have hnewton' (k : ℕ) (hk : 0 < k) :
      power k = (-1) ^ (k + 1) * (k : ℂ) * e k -
        ∑ a ∈ (antidiagonal k).filter (fun a => a.1 ∈ Set.Ioo 0 k),
          (-1) ^ a.1 * e a.1 * power a.2 := by
    have h := congrArg φ (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℂ k hk)
    simpa only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, heval, hpval] using h
  have hcoeff (k : ℕ) (hk : k ≤ N) :
      p.coeff k = (-1) ^ (N - k) * e (N - k) := by
    have h := Finset.prod_X_add_C_coeff (univ : Finset (Fin N)) (fun i => -z i)
      (show k ≤ (univ : Finset (Fin N)).card by simpa using hk)
    simp only [card_univ, Fintype.card_fin, map_neg, ← sub_eq_add_neg] at h
    change p.coeff k = _ at h
    rw [h]
    dsimp [e]
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro s hs
    rw [prod_neg, (mem_powersetCard.mp hs).2]
  have hmonic : p.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (z i))
  have hdegree : p.natDegree = N := by
    simpa [p, N] using (natDegree_finsetProd_X_sub_C_eq_card (univ : Finset (Fin N)) z)
  constructor
  · intro hd
    have hvanish (k : ℕ) (hk : 0 < k) (hk' : k ≤ 2 * m) : e k = 0 := by
      have hz : (∑ a ∈ (antidiagonal k).filter (fun a => a.1 < k),
          (-1 : ℂ) ^ a.1 * e a.1 * power a.2) = 0 := by
        apply sum_eq_zero
        intro a ha
        obtain ⟨ha, ha'⟩ := mem_filter.mp ha
        have heq := mem_antidiagonal.mp ha
        rw [show power a.2 = 0 from hd a.2 (by omega) (by omega), mul_zero]
      have hzero := hnewton k
      rw [hz, mul_zero] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hk.ne')
    have htop : e (N - 1) = 0 := by
      let emb : Fin N ↪ Finset (Fin N) :=
        ⟨fun j => univ.erase j, fun i _ hij => (erase_inj univ (mem_univ i)).mp hij⟩
      have hsets : (univ : Finset (Fin N)).powersetCard (N - 1) = univ.map emb := by
        ext s
        constructor
        · intro hs
          have hk := (mem_powersetCard.mp hs).2
          have hsc : sᶜ.card = 1 := by rw [card_compl, Fintype.card_fin, hk]; dsimp [N]; omega
          obtain ⟨j, hj⟩ := card_eq_one.mp hsc
          refine mem_map.mpr ⟨j, mem_univ j, ?_⟩
          simp only [emb, Function.Embedding.coeFn_mk, ← compl_singleton, ← hj, compl_compl]
        · intro hs
          obtain ⟨j, _, rfl⟩ := mem_map.mp hs
          refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
          change (univ.erase j : Finset (Fin N)).card = N - 1
          simp
      have hconj (j : Fin N) : z j * star (z j) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit j]
        norm_num
      have hprod (j : Fin N) :
          (∏ i ∈ univ.erase j, z i) = (∏ i, z i) * star (z j) := by
        rw [← prod_erase_mul _ _ (mem_univ j), mul_assoc, hconj, mul_one]
      have hs : (∑ j, star (z j)) = 0 := by
        have hl := hd 1 (by decide) (by omega)
        simp only [pow_one] at hl
        have hstar := congrArg (starRingEnd ℂ) hl
        simpa only [map_sum, map_zero, starRingEnd_apply] using hstar
      dsimp [e]
      rw [hsets, sum_map]
      change (∑ j, ∏ i ∈ univ.erase j, z i) = 0
      calc
        (∑ j, ∏ i ∈ univ.erase j, z i) = ∑ j, (∏ i, z i) * star (z j) :=
          sum_congr rfl (fun j _ => hprod j)
        _ = 0 := by rw [← mul_sum, hs, mul_zero]
    refine ⟨-p.coeff 0, ?_, ?_⟩
    · rw [norm_neg, coeff_zero_eq_eval_zero]
      simp [p, eval_prod, norm_prod, hunit]
    · change p = X ^ N - C (-p.coeff 0)
      ext k
      by_cases hk₀ : k = 0
      · subst k
        simp
      by_cases hkN : k = N
      · subst k
        have hlead : p.coeff N = 1 := hdegree ▸ hmonic.coeff_natDegree
        rw [hlead]
        simp [Polynomial.coeff_C, hk₀]
      by_cases hkl : k < N
      · have he : e (N - k) = 0 := by
          by_cases hk : k = 1
          · simpa [hk] using htop
          exact hvanish _ (by omega) (by dsimp [N] at *; omega)
        rw [hcoeff k hkl.le, he, mul_zero]
        simp [coeff_X_pow, Polynomial.coeff_C, hk₀, hkN]
      · have hgt : N < k := by omega
        rw [coeff_eq_zero_of_natDegree_lt (hdegree ▸ hgt)]
        simp [coeff_X_pow, Polynomial.coeff_C, hk₀, hkN]
  · rintro ⟨a, _, ha⟩ k hk hk'
    change power k = 0
    change p = X ^ N - C a at ha
    have he (j : ℕ) (hj : 0 < j) (hj' : j < N) : e j = 0 := by
      have hc := hcoeff (N - j) (by omega)
      rw [show N - (N - j) = j by omega, ha] at hc
      have hz : (X ^ N - C a : ℂ[X]).coeff (N - j) = 0 := by
        simp [coeff_X_pow, Polynomial.coeff_C, show N - j ≠ 0 by omega, show N - j ≠ N by omega]
      rw [hz] at hc
      exact (mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hkN : k < N := by dsimp [N]; omega
    rw [hnewton' k hk, he k hk hkN, mul_zero, zero_sub, neg_eq_zero]
    apply sum_eq_zero
    intro a ha
    have hj := (mem_filter.mp ha).2
    rw [he a.1 hj.1 (hj.2.trans hkN), mul_zero, zero_mul]
