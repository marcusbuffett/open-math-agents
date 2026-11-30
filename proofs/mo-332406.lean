import OMAStatements.S_mo_332406
import Mathlib

open Set OMA.S_mo_332406

private def sign (s : Bool) : ℝ := if s then 1 else -1

theorem OMA.solution : type_of% @OMA.S_mo_332406.main := by
  classical
  intro n hn
  let v : Fin n × Bool → Space n := fun ib ↦ Pi.single ib.1 (sign ib.2)
  let P := convexHull ℝ (Set.range v)
  have hP : Convex ℝ P := convex_convexHull ℝ _
  have hfin : (P.extremePoints ℝ).Finite :=
    (Set.finite_range v).subset extremePoints_convexHull_subset
  have hcomp : IsCompact P := (Set.finite_range v).isCompact_convexHull ℝ
  let j₀ : Fin n := ⟨0, by omega⟩
  have hv (i : Fin n) (b : Bool) : v (i, b) ∈ P :=
    subset_convexHull ℝ _ ⟨(i, b), rfl⟩
  have hne : P.Nonempty := ⟨v (j₀, true), hv _ _⟩
  have he : (P.extremePoints ℝ).Nonempty := hcomp.extremePoints_nonempty hne
  have hHull : convexHull ℝ (P.extremePoints ℝ) = P := by
    simpa [(hfin.isClosed_convexHull ℝ).closure_eq] using closure_convexHull_extremePoints hcomp hP
  refine ⟨v, v, Subset.rfl, ?_, ?_⟩
  · simpa [P] using he
  intro k a b hrep
  have hrep' : P = {x | ∀ j, a j x ≤ b j} := by
    change convexHull ℝ (P.extremePoints ℝ ∩ P.extremePoints ℝ) = _ at hrep
    simpa [hHull] using hrep
  have hzero : (0 : Space n) ∈ P := by
    have hh := hP (hv j₀ false) (hv j₀ true) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    convert hh using 1
    ext i
    by_cases hi : i = j₀ <;> simp [v, sign, hi]
  let D : ℝ := (n : ℝ) - 1
  have hD : 0 < D := by
    have hh : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [D]
    linarith
  let w (s : Fin n → Bool) : Space n := fun i ↦ sign (s i) / D
  have hout (s : Fin n → Bool) : w s ∉ P := by
    let F : Space n →ₗ[ℝ] ℝ := ∑ i, sign (s i) • LinearMap.proj i
    have hf (x : Space n) : F x = ∑ i, sign (s i) * x i := by simp [F]
    have hp : P ⊆ {x | F x ≤ 1} := by
      apply convexHull_min _ (convex_halfSpace_le F.isLinear 1)
      rintro x ⟨⟨i, c⟩, rfl⟩
      change F (v (i, c)) ≤ 1
      rw [hf, Finset.sum_eq_single i]
      · simp only [v, Pi.single_eq_same]
        cases hs : s i <;> cases c <;> norm_num [sign]
      · intro l _ hl
        simp [v, hl]
      · simp
    intro hw
    have hl : F (w s) ≤ 1 := hp hw
    have hterm (i : Fin n) : sign (s i) * w s i = D⁻¹ := by
      cases hs : s i <;> simp [w, hs, sign, div_eq_mul_inv]
    rw [hf] at hl
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
    rw [← div_eq_mul_inv, div_le_one hD] at hl
    dsimp [D] at hl
    linarith
  have hmid (s t : Fin n → Bool) (hst : s ≠ t) :
      (1 / 2 : ℝ) • w s + (1 / 2 : ℝ) • w t ∈ P := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hst
    let u (i : Fin n) := if s i = t i then v (i, s i) else 0
    let U := Finset.univ.erase j
    have hcard : U.card = n - 1 := by simp [U]
    have hsum : ∑ _i ∈ U, D⁻¹ = 1 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      have heD : ((n - 1 : ℕ) : ℝ) = D := by
        dsimp [D]
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [heD, mul_inv_cancel₀ hD.ne']
    have hmem := hP.sum_mem (t := U) (w := fun _ ↦ D⁻¹) (z := u)
      (fun _ _ ↦ inv_nonneg.mpr hD.le) hsum (fun i _ ↦ by
        by_cases h : s i = t i <;> simp [u, h, hv, hzero])
    convert hmem using 1
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    by_cases hi : i ∈ U
    · rw [Finset.sum_eq_single_of_mem i hi]
      · by_cases hst' : s i = t i
        · simp [u, hst', v, w, div_eq_mul_inv]
          ring
        · cases hs : s i <;> cases ht : t i <;> simp_all [u, w, sign] <;> ring
      · intro l _ hl
        by_cases h : s l = t l
        · simp [u, h, v, Ne.symm hl]
        · simp [u, h]
    · have hij : i = j := by simpa [U] using hi
      subst i
      rw [Finset.sum_eq_zero]
      · cases hs : s j <;> cases ht : t j <;> simp_all [w, sign] <;> ring
      · intro l hl
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        by_cases h : s l = t l
        · simp [u, h, v, Ne.symm hlj]
        · simp [u, h]
  have hnrep (s : Fin n → Bool) : ∃ i : Fin k, b i < a i (w s) := by
    have hh := hout s
    rw [hrep'] at hh
    change ¬ ∀ j, a j (w s) ≤ b j at hh
    simpa only [not_forall, not_le] using hh
  choose pick hpick using hnrep
  have hinj : Function.Injective pick := by
    intro s t ht
    by_contra hst
    have hmid' : ∀ j, a j ((1 / 2 : ℝ) • w s + (1 / 2 : ℝ) • w t) ≤ b j :=
      by
        have hm := hmid s t hst
        rw [hrep'] at hm
        exact hm
    have hk := hmid' (pick s)
    simp only [map_add, map_smul, smul_eq_mul] at hk
    have hs := hpick s
    have ht' := hpick t
    rw [← ht] at ht'
    linarith
  simpa using Fintype.card_le_of_injective pick hinj
