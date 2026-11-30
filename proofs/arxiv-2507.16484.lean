import OMAStatements.S_arxiv_2507_16484

open OMA.S_arxiv_2507_16484

private theorem unpack_dot (u v : Vec) :
    dot u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [dot, Fin.sum_univ_succ]
  ring

private theorem square_bound {x a : ℝ} (hx : |x| ≤ a) (ha : 0 ≤ a) : x^2 ≤ a^2 :=
  sq_le_sq.mpr (by rwa [abs_of_nonneg ha])

private theorem abs_bound {x a : ℝ} (hx : x^2 ≤ a^2) (ha : 0 ≤ a) : |x| ≤ a :=
  (abs_of_nonneg ha) ▸ sq_le_sq.mp hx

private theorem coord_bound {u : Vec} (hu : dot u u = 1) (i : Fin 4) : |u i| ≤ 1 := by
  apply abs_bound _ zero_le_one
  rw [unpack_dot] at hu
  fin_cases i
  · change u 0 ^ 2 ≤ 1 ^ 2
    nlinarith only [hu, sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  · change u 1 ^ 2 ≤ 1 ^ 2
    nlinarith only [hu, sq_nonneg (u 0), sq_nonneg (u 2), sq_nonneg (u 3)]
  · change u 2 ^ 2 ≤ 1 ^ 2
    nlinarith only [hu, sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 3)]
  · change u 3 ^ 2 ≤ 1 ^ 2
    nlinarith only [hu, sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

set_option maxHeartbeats 600000 in
private theorem suitable {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 10000)
    {u : Vec} {l : ℝ} (hu : dot u u = 1) (he : eig t u l)
    (hr : dot (tail t) (lift u) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 * dot (lift u) (lift u)) :
    |u 0| ≤ 1 / 1000 ∧ |u 1| ≤ 1 / 10 ∧ |u 2| ≤ 1 / 10 ∧ 9 / 10 ≤ |u 3| := by
  have h0 := coord_bound hu 0
  have h1 := coord_bound hu 1
  have h2 := coord_bound hu 2
  have h3 := coord_bound hu 3
  have hb : |u 1 + u 3| ≤ 2 := by linarith [abs_add_le (u 1) (u 3)]
  have h0s : (u 0)^2 ≤ 1 := by simpa using square_bound h0 zero_le_one
  have h2s : (u 2)^2 ≤ 1 := by simpa using square_bound h2 zero_le_one
  have hbs : (u 1 + u 3)^2 ≤ 4 := by
    have h := square_bound hb (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h
    exact h
  have ha4 : diagonalOffset 4 = 3 := by decide +kernel
  have ha3 : diagonalOffset 3 = 2 := by decide +kernel
  simp only [tail, ha4, ha3] at hr
  norm_num at hr
  change (dot ![2, t, 0, 0] (lift u)) ^ 2 ≤ _ at hr
  rw [unpack_dot, unpack_dot (lift u)] at hr
  change (2 * u 0 + t * (u 1 + u 3) + 0 * u 2 + 0 * 0)^2 ≤
    (1 / 100000000 : ℝ) * (u 0 * u 0 + (u 1 + u 3) * (u 1 + u 3) + u 2 * u 2 + 0 * 0) at hr
  have hn : |2 * u 0 + t * (u 1 + u 3)| ≤ 3 / 10000 := by
    apply abs_bound _ (by norm_num)
    nlinarith only [hr, h0s, h2s, hbs]
  have htb : |t * (u 1 + u 3)| ≤ 2 / 10000 := by
    rw [abs_mul, abs_of_nonneg ht₀]
    nlinarith [mul_nonneg ht₀ (show 0 ≤ 2 - |u 1 + u 3| by linarith)]
  have hx : |u 0| ≤ 1 / 1000 := by
    have hc := abs_add_le (2 * u 0 + t * (u 1 + u 3)) (-(t * (u 1 + u 3)))
    rw [show 2 * u 0 + t * (u 1 + u 3) + -(t * (u 1 + u 3)) = 2 * u 0 by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_neg] at hc
    linarith
  simp only [eig, ha4, ha3] at he
  norm_num at he
  rcases he with ⟨ha, hb', hc, hd⟩
  have hxy : |u 0 * u 1| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul h0 h1 (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hxz : |u 0 * u 2| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul h0 h2 (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hyw : |u 1 * u 3| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul h1 h3 (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hys : (u 1)^2 ≤ 1 := by simpa using square_bound h1 zero_le_one
  have hws : (u 3)^2 ≤ 1 := by simpa using square_bound h3 zero_le_one
  have hle : |l| ≤ 16 := by
    have sumEq : l = 4 * (u 0 * u 1) + 4 * (u 0 * u 2) +
        (1 + 3 * t) * (u 1)^2 - (u 2)^2 +
        2 * t * (u 1 * u 3) + (1 + 2 * t) * (u 3)^2 := by
      rw [unpack_dot] at hu
      linear_combination -l * hu - u 0 * ha - u 1 * hb' - u 2 * hc - u 3 * hd
    rw [abs_le]
    have aa := abs_le.mp hxy
    have bb := abs_le.mp hxz
    have cc := abs_le.mp hyw
    constructor <;> nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3),
      mul_nonneg ht₀ (show 0 ≤ 1 - (u 1)^2 by linarith),
      mul_nonneg ht₀ (show 0 ≤ 1 - (u 3)^2 by linarith),
      mul_nonneg ht₀ (show 0 ≤ 1 - u 1 * u 3 by linarith),
      mul_nonneg ht₀ (show 0 ≤ 1 + u 1 * u 3 by linarith),
      mul_nonneg ht₀ (sq_nonneg (u 1)), mul_nonneg ht₀ (sq_nonneg (u 3))]
  have hh : |u 1 + u 2| ≤ 1 / 100 := by
    have h := congrArg abs ha
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    have := mul_le_mul hle hx (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 16)
    linarith
  have hyz : |u 1| ≤ 1 / 10 ∧ |u 2| ≤ 1 / 10 := by
    by_cases hcase : (1 / 2 : ℝ) ≤ |l + 1|
    · have eq : (l + 1) * u 2 = 2 * u 0 := by linarith
      have hes := congrArg abs eq
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hes
      have hz' : |u 2| ≤ 4 / 1000 := by
        nlinarith [mul_nonneg (show 0 ≤ |l+1| - 1/2 by linarith) (abs_nonneg (u 2))]
      have hyy := abs_add_le (u 1 + u 2) (-u 2)
      rw [add_neg_cancel_right, abs_neg] at hyy
      exact ⟨by linarith, by linarith⟩
    · have hl : l ≤ -1 / 2 := by have := le_abs_self (l + 1); linarith
      have coef : 1 ≤ 1 + 3 * t - l := by linarith
      have eq : (1 + 3 * t - l) * u 1 = -(2 * u 0 + t * u 3) := by linarith [hb']
      have hes := congrArg abs eq
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + 3 * t - l), abs_neg] at hes
      have htn : |t * u 3| ≤ 1 / 10000 := by
        rw [abs_mul, abs_of_nonneg ht₀]
        nlinarith [mul_nonneg ht₀ (show 0 ≤ 1 - |u 3| by linarith)]
      have hf := abs_add_le (2 * u 0) (t * u 3)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hf
      have hy' : |u 1| ≤ 3 / 1000 := by
        nlinarith [mul_nonneg (show 0 ≤ (1 + 3 * t - l) - 1 by linarith) (abs_nonneg (u 1))]
      have hzz := abs_add_le (u 2 + u 1) (-u 1)
      rw [add_neg_cancel_right, abs_neg, add_comm (u 2) (u 1)] at hzz
      exact ⟨by linarith, by linarith⟩
  have hws' : 9 / 10 ≤ |u 3| := by
    rw [unpack_dot] at hu
    have h0' := square_bound hx (by norm_num : (0 : ℝ) ≤ 1/1000)
    have h1' := square_bound hyz.1 (by norm_num : (0 : ℝ) ≤ 1/10)
    have h2' := square_bound hyz.2 (by norm_num : (0 : ℝ) ≤ 1/10)
    have h : (9/10 : ℝ)^2 ≤ (u 3)^2 := by nlinarith only [hu, h0', h1', h2']
    have hh := sq_le_sq.mp h
    norm_num at hh
    exact hh
  exact ⟨hx, hyz.1, hyz.2, hws'⟩


private theorem same_index {s : Fin 4 → Vec} {i j : Fin 4}
    (ho : ∀ a b, dot (s a) (s b) = if a = b then 1 else 0)
    (hi : |s i 0| ≤ 1/1000 ∧ |s i 1| ≤ 1/10 ∧ |s i 2| ≤ 1/10 ∧ 9/10 ≤ |s i 3|)
    (hj : |s j 0| ≤ 1/1000 ∧ |s j 1| ≤ 1/10 ∧ |s j 2| ≤ 1/10 ∧ 9/10 ≤ |s j 3|) :
    i = j := by
  by_contra hij
  have hh := ho i j
  rw [if_neg hij, unpack_dot] at hh
  have h0 : |s i 0 * s j 0| ≤ 1/1000000 := by
    rw [abs_mul]
    exact (mul_le_mul hi.1 hj.1 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have h1 : |s i 1 * s j 1| ≤ 1/100 := by
    rw [abs_mul]
    exact (mul_le_mul hi.2.1 hj.2.1 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have h2 : |s i 2 * s j 2| ≤ 1/100 := by
    rw [abs_mul]
    exact (mul_le_mul hi.2.2.1 hj.2.2.1 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have h3 : (81/100 : ℝ) ≤ |s i 3 * s j 3| := by
    rw [abs_mul]
    exact (show (9/10 : ℝ) * (9/10) ≤ _ from
      mul_le_mul hi.2.2.2 hj.2.2.2 (by norm_num) (abs_nonneg _)).trans' (by norm_num)
  rw [abs_le] at h0 h1 h2
  rw [le_abs] at h3
  rcases h3 with h3 | h3 <;> linarith

private theorem no_selection {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 10000)
    (s : Fin 4 → Vec) (l : Fin 4 → ℝ)
    (hs : ∀ i, eig t (s i) (l i))
    (ho : ∀ i j, dot (s i) (s j) = if i = j then 1 else 0)
    (I : Finset (Fin 4)) :
    ¬ within t (1/10000) s I := by
  rintro ⟨hr, v, hv, hdist⟩
  have hu (i : Fin 4) : dot (s i) (s i) = 1 := by simpa using ho i i
  have hEach (i : Fin 4) (hi : i ∈ I) :
      |s i 0| ≤ 1/1000 ∧ |s i 1| ≤ 1/10 ∧ |s i 2| ≤ 1/10 ∧ 9/10 ≤ |s i 3| := by
    exact suitable ht₀ ht₁ (hu i) (hs i) (hr (lift (s i)) (Submodule.subset_span ⟨s i,
      ⟨i, hi, rfl⟩, rfl⟩))
  have hOne : ∀ i ∈ I, ∀ j ∈ I, i = j := fun i hi j hj =>
    same_index ho (hEach i hi) (hEach j hj)
  rw [unpack_dot] at hdist
  change (v 0 - 0) * (v 0 - 0) + (v 1 - 0) * (v 1 - 0) +
    (v 2 - 1) * (v 2 - 1) + (v 3 - 0) * (v 3 - 0) ≤ _ at hdist
  simp only [sub_zero] at hdist
  have hdy : |v 1| ≤ 1/10000 := by
    apply abs_bound _ (by norm_num)
    nlinarith only [hdist, sq_nonneg (v 0), sq_nonneg (v 2 - 1), sq_nonneg (v 3)]
  have hdz : |v 2 - 1| ≤ 1/10000 := by
    apply abs_bound _ (by norm_num)
    nlinarith only [hdist, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 3)]
  by_cases hI : I.Nonempty
  · obtain ⟨i, hi⟩ := hI
    have hI' : I = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨fun hj => hOne j hj i hi, fun hj => hj ▸ hi⟩
    rw [hI'] at hv
    simp only [Finset.coe_singleton, Set.image_singleton] at hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
    have hco (j : Fin 4) := congrFun hc j
    have hY : c * (s i 1 + s i 3) = v 1 := by simpa [lift] using hco 1
    have hZ : c * s i 2 = v 2 := by simpa [lift] using hco 2
    have hA := (hEach i hi)
    have hlarge : (4/5 : ℝ) ≤ |s i 1 + s i 3| := by
      have h := abs_add_le (s i 1 + s i 3) (-(s i 1))
      rw [add_comm (s i 1) (s i 3), add_neg_cancel_right, abs_neg] at h
      rw [add_comm (s i 3) (s i 1)] at h
      linarith [hA.2.1, hA.2.2.2]
    have hab := congrArg abs hY
    rw [abs_mul] at hab
    have hcsmall : |c| ≤ 1/1000 := by
      nlinarith [mul_nonneg (abs_nonneg c) (show 0 ≤ |s i 1 + s i 3| - 4/5 by linarith)]
    have hcZ := congrArg abs hZ
    rw [abs_mul] at hcZ
    have hsmall := mul_le_mul hcsmall hA.2.2.1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/1000)
    linarith [neg_le_abs (v 2 - 1), le_abs_self (v 2)]
  · have hz : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    rw [hz] at hv
    simp at hv
    norm_num [hv] at hdz


set_option maxHeartbeats 600000 in
private theorem has_eigenbasis (t : ℝ) :
    ∃ (s : Fin 4 → Vec) (l : Fin 4 → ℝ),
      (∀ i, eig t (s i) (l i)) ∧
      ∀ i j, dot (s i) (s j) = if i = j then 1 else 0 := by
  let a : ℝ := diagonalOffset 4
  let b : ℝ := diagonalOffset (diagonalOffset 4)
  let g := (4 - a) * t
  let T : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 2, 2, 0; 2, 1 + a * t, 0, g; 2, 0, -1, 0; 0, g, 0, 1 + b * t]
  have hT : T.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Matrix.conjTranspose_apply]
  let U := hT.eigenvectorBasis
  refine ⟨fun i => U i, hT.eigenvalues, ?_, ?_⟩
  · intro i
    have eq (j : Fin 4) := congrFun (hT.mulVec_eigenvectorBasis i) j
    unfold eig
    dsimp only
    constructor
    · simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_add] using eq 0
    constructor
    · simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc] using eq 1
    constructor
    · simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg] using eq 2
    · simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using eq 3
  · intro i j
    simpa [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
      (orthonormal_iff_ite.mp U.orthonormal i j)

private theorem failure : ¬ continuationBounds := by
  rintro ⟨m, h⟩
  let j := max 14 m
  let t : ℝ := (1/2)^j
  obtain ⟨s, l, he, ho⟩ := has_eigenbasis t
  obtain ⟨I, hI⟩ := h j le_rfl s l he ho
  have h0 : 0 ≤ t := by dsimp [t]; positivity
  have hj : 14 ≤ j := le_max_left _ _
  have h1 : t ≤ 1/10000 := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 ≤ 1) hj).trans (by norm_num)
  exact no_selection h0 h1 s l he ho I hI

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_16484.main) := by
  exact failure
