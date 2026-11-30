import OMAStatements.S_mo_461420
import Mathlib

open Finset OMA.S_mo_461420

theorem OMA.solution : type_of% @OMA.S_mo_461420.main := by
  intro V _ _ _ G _
  dsimp only
  let d := metricTable G
  have hzero (x y : Copies V) : d x y = 0 ↔ x = y := by
    unfold d metricTable
    split_ifs <;> simp_all
  have hle (x y : Copies V) : d x y ≤ 2 := by
    unfold d metricTable
    split_ifs <;> decide
  have hnear (x y : Copies V) :
      d x y ≤ 1 ↔ x.1 = y.1 ∧ (x.2 = y.2 ∨ G.Adj x.2 y.2) := by
    by_cases he : x = y
    · simp [d, metricTable, he]
    · rw [show d x y = _ from if_neg he]
      by_cases h : x.1 = y.1 ∧ G.Adj x.2 y.2
      · simp [h]
      · simp [h, and_or_left, show ¬ (x.1 = y.1 ∧ x.2 = y.2) from
          fun hp => he (Prod.ext hp.1 hp.2)]
  refine ⟨hzero, ?_, ?_, ?_⟩
  · intro x y
    simp [metricTable, eq_comm, G.adj_comm]
  · intro x y z
    by_cases hxy : x = y
    · subst y
      simp [metricTable]
    by_cases hyz : y = z
    · subst z
      simp [metricTable]
    have h₁ : d x y ≠ 0 := mt (hzero x y).mp hxy
    have h₂ : d y z ≠ 0 := mt (hzero y z).mp hyz
    have hz := hle x z
    change d x z ≤ d x y + d y z
    omega
  intro k
  constructor
  · intro h
    let c : Copies V := (0, Classical.choice ‹Nonempty V›)
    obtain ⟨C, hC, hcover⟩ := h c 2 (by norm_num)
    let fiber (i : Fin (Fintype.card V + 1)) := C.filter (fun x => x.1 = i)
    have hsum : C.card = ∑ i : Fin (Fintype.card V + 1), (fiber i).card :=
      card_eq_sum_card_fiberwise (f := Prod.fst) fun _ _ => mem_univ _
    have hfiber : ∃ i, (fiber i).card ≤ k := by
      by_contra! hf
      have hm : (Fintype.card V + 1) * (k + 1) ≤ C.card := by
        rw [hsum]
        simpa using (sum_le_sum fun i (_ : i ∈ (univ : Finset
          (Fin (Fintype.card V + 1)))) => Nat.succ_le_of_lt (hf i))
      rw [Nat.mul_succ] at hm
      omega
    obtain ⟨i, hi⟩ := hfiber
    refine ⟨(fiber i).image Prod.snd, card_image_le.trans hi, ?_⟩
    intro x
    obtain ⟨y, hy, hdist⟩ := hcover (i, x) (by exact_mod_cast hle c (i, x))
    have hdist' : d y (i, x) ≤ 1 := by
      norm_num at hdist
      exact_mod_cast hdist
    obtain ⟨hp, hadj⟩ := (hnear y (i, x)).mp hdist'
    exact ⟨y.2, mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hp⟩, rfl⟩, hadj⟩
  · rintro ⟨D, hD, hdom⟩ c r hr
    obtain ⟨_, hy, _⟩ := hdom c.2
    have hk : 1 ≤ k := (Nat.succ_le_of_lt (D.card_pos.mpr ⟨_, hy⟩)).trans hD
    have hcard : Fintype.card V + 1 ≤ (Fintype.card V + 1) * k := by
      simpa using Nat.mul_le_mul_left (Fintype.card V + 1) hk
    by_cases hbig : 2 ≤ r
    · refine ⟨univ ×ˢ D, ?_, ?_⟩
      · simpa using Nat.mul_le_mul_left (Fintype.card V + 1) hD
      · intro x _
        obtain ⟨y, hy, hadj⟩ := hdom x.2
        refine ⟨(x.1, y), mem_product.mpr ⟨mem_univ _, hy⟩, ?_⟩
        have hxy := (hnear (x.1, y) x).mpr ⟨rfl, hadj⟩
        have hreal : (d (x.1, y) x : ℝ) ≤ 1 := by exact_mod_cast hxy
        linarith
    · refine ⟨univ.image (Prod.mk c.1), card_image_le.trans ?_, ?_⟩
      · exact (card_univ (α := V)).trans_le (Nat.le_succ _ |>.trans hcard)
      · intro x hx
        have hsmall : (d c x : ℝ) < 2 := hx.trans_lt (lt_of_not_ge hbig)
        have hsmall' : d c x < 2 := by exact_mod_cast hsmall
        have hc := ((hnear c x).mp (by omega)).1
        exact ⟨x, mem_image.mpr ⟨x.2, mem_univ _, Prod.ext hc rfl⟩, by
          change (d x x : ℝ) ≤ r / 2
          rw [(hzero x x).mpr rfl]
          exact_mod_cast (div_nonneg hr (by norm_num : (0 : ℝ) ≤ 2))⟩
