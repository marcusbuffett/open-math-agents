import OMAStatements.S_arxiv_2503_06459

open MeasureTheory
open scoped Matrix
open OMA.S_arxiv_2503_06459

private theorem continuousRow {n : ℕ} (parts : Fin (n + 1) → ℝ) (d j : ℕ) :
    Continuous (fun z : Cell n → ℝ => rowEntry parts z d j) := by
  cases d with
  | zero =>
    unfold rowEntry
    split_ifs <;> exact continuous_const
  | succ d =>
    by_cases h : d + j < n
    · let p : Cell n := ⟨(⟨d, by omega⟩, ⟨j, by omega⟩), h⟩
      simpa only [rowEntry, dif_pos h] using
        (continuous_apply p : Continuous (fun z : Cell n → ℝ => z p))
    · simpa only [rowEntry, dif_neg h] using
        (continuous_const : Continuous (fun _ : Cell n → ℝ => (0 : ℝ)))

private theorem continuousPairing {n : ℕ} (parts x : Fin (n + 1) → ℝ) :
    Continuous (fun z : Cell n → ℝ => x ⬝ᵥ weights parts z) := by
  unfold dotProduct
  apply continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  exact (continuous_finsetSum _ fun j _ => continuousRow parts _ j).sub
    (continuous_finsetSum _ fun j _ => continuousRow parts _ j)

private theorem gtClosed {n : ℕ} (parts : Fin (n + 1) → ℝ) : IsClosed (gt parts) := by
  rw [show gt parts =
      ⋂ p : Cell n, {z | rowEntry parts z p.val.1 (p.val.2 + 1 : ℕ) ≤ z p} ∩
        {z | z p ≤ rowEntry parts z p.val.1 p.val.2} by ext z; simp [gt]]
  exact isClosed_iInter fun p =>
    (isClosed_le (continuousRow parts _ _) (continuous_apply p)).inter
      (isClosed_le (continuous_apply p) (continuousRow parts _ _))

private theorem gtCompact {n : ℕ} (parts : Fin (n + 1) → ℝ) : IsCompact (gt parts) := by
  let M := ∑ i, |parts i|
  have hM (i : Fin (n + 1)) : parts i ∈ Set.Icc (-M) M :=
    abs_le.mp (Finset.single_le_sum (f := fun i => |parts i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hrow {z : Cell n → ℝ} (hz : z ∈ gt parts) (d j : ℕ) (h : d + j < n + 1) :
      rowEntry parts z d j ∈ Set.Icc (-M) M := by
    induction d generalizing j with
    | zero =>
      have hj : j < n + 1 := by omega
      simpa [rowEntry, hj] using hM ⟨j, hj⟩
    | succ d ih =>
      have h' : d + j < n := by omega
      let p : Cell n := ⟨(⟨d, by omega⟩, ⟨j, by omega⟩), h'⟩
      have hp := hz p
      have hl := ih (j + 1) (by omega)
      have hr := ih j (by omega)
      simp only [rowEntry, dif_pos h']
      exact ⟨hl.1.trans hp.1, hp.2.trans hr.2⟩
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi (s := fun _ : Cell n => Set.Icc (-M) M) fun _ => isCompact_Icc)
    (gtClosed parts) ?_
  intro z hz p _
  have hp := hz p
  have hb := p.property
  exact ⟨(hrow hz _ _ (by omega)).1.trans hp.1, hp.2.trans (hrow hz _ _ (by omega)).2⟩

private noncomputable def midpointRow {n : ℕ} (parts : Fin (n + 1) → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if h : j < n + 1 then parts ⟨j, h⟩ else 0
  | d + 1, j => (midpointRow parts d j + midpointRow parts d (j + 1)) / 2

private theorem gtPositive {n : ℕ} (parts : Fin (n + 1) → ℝ) (hparts : StrictAnti parts) :
    0 < volume (gt parts) := by
  let U : Set (Cell n → ℝ) :=
    {z | ∀ p : Cell n, rowEntry parts z p.val.1 (p.val.2 + 1 : ℕ) < z p ∧
                       z p < rowEntry parts z p.val.1 p.val.2}
  have hu : U ⊆ gt parts := fun _ h p => ⟨(h p).1.le, (h p).2.le⟩
  have ho : IsOpen U := by
    rw [show U =
        ⋂ p : Cell n, {z | rowEntry parts z p.val.1 (p.val.2 + 1 : ℕ) < z p} ∩
          {z | z p < rowEntry parts z p.val.1 p.val.2} by ext z; simp [U]]
    exact isOpen_iInter_of_finite fun p =>
      (isOpen_lt (continuousRow parts _ _) (continuous_apply p)).inter
        (isOpen_lt (continuous_apply p) (continuousRow parts _ _))
  have hdesc (d j : ℕ) (h : d + (j + 1) < n + 1) :
      midpointRow parts d (j + 1) < midpointRow parts d j := by
    induction d generalizing j with
    | zero =>
      have h₁ : j < n + 1 := by omega
      have h₂ : j + 1 < n + 1 := by omega
      simp only [midpointRow, dif_pos h₁, dif_pos h₂]
      exact hparts (show (⟨j, h₁⟩ : Fin (n + 1)) < ⟨j + 1, h₂⟩ from Nat.lt_succ_self j)
    | succ d ih =>
      simp only [midpointRow]
      have h₁ := ih j (by omega)
      have h₂ := ih (j + 1) (by omega)
      linarith
  let z : Cell n → ℝ := fun p => midpointRow parts (p.val.1 + 1 : ℕ) p.val.2
  have hz (d j : ℕ) (h : d + j < n + 1) :
      rowEntry parts z d j = midpointRow parts d j := by
    cases d with
    | zero => rfl
    | succ d =>
      have h' : d + j < n := by omega
      simp only [rowEntry, dif_pos h']
      rfl
  have hn : U.Nonempty := by
    refine ⟨z, fun p => ?_⟩
    have hp := p.property
    rw [hz _ _ (by omega), hz _ _ (by omega)]
    change midpointRow parts p.val.1 (p.val.2 + 1 : ℕ) <
        midpointRow parts (p.val.1 + 1 : ℕ) p.val.2 ∧
      midpointRow parts (p.val.1 + 1 : ℕ) p.val.2 < midpointRow parts p.val.1 p.val.2
    simp only [midpointRow]
    have hd := hdesc p.val.1 p.val.2 (by omega)
    constructor <;> linarith
  exact (ho.measure_pos volume hn).trans_le (measure_mono hu)

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_06459.main := by
  intro n _ parts μ hparts _ _ _
  let V := Fin (n + 1) → ℝ
  let D := volume.restrict (gt parts)
  have hne : D ≠ 0 := by
    intro h
    have hpos := gtPositive parts hparts
    have hzero : D Set.univ = 0 := by simp [h]
    rw [show D Set.univ = volume (gt parts) from Measure.restrict_apply_univ _] at hzero
    exact hpos.ne' hzero
  let : NeZero D := ⟨hne⟩
  let F (x : V) (t : ℝ) (z : Cell n → ℝ) := Real.exp (x ⬝ᵥ weights parts z - t)
  let L (x : V) := Real.log (schurIntegral parts x)
  have hInt (x : V) (t : ℝ) : Integrable (F x t) D :=
    ((continuousPairing parts x).sub continuous_const).rexp.continuousOn.integrableOn_compact
      (gtCompact parts)
  have hIntegral (x : V) (t : ℝ) : (∫ z, F x t z ∂D) =
      Real.exp (-t) * schurIntegral parts x := by
    simp_rw [F, sub_eq_add_neg, Real.exp_add, mul_comm _ (Real.exp (-t)), integral_const_mul]
    rfl
  have hS (x : V) : 0 < schurIntegral parts x := by
    apply integral_exp_pos (μ := D)
    simpa only [F, sub_zero] using hInt x 0
  have hNormalize (x : V) : (∫ z, F x (L x) z ∂D) = 1 := by
    rw [hIntegral, Real.exp_neg, show Real.exp (L x) = schurIntegral parts x from Real.exp_log (hS x),
      inv_mul_cancel₀ (hS x).ne']
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let u : V := a • x + b • y
  let t := a * L x + b * L y
  have hpt (z : Cell n → ℝ) : F u t z ≤ a * F x (L x) z + b * F y (L y) z := by
    have harg : u ⬝ᵥ weights parts z - t =
        a * (x ⬝ᵥ weights parts z - L x) + b * (y ⬝ᵥ weights parts z - L y) := by
      dsimp [u, t]
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
      ring
    dsimp only [F]
    rw [harg]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hm := integral_mono (hInt u t) (((hInt x (L x)).const_mul a).add
    ((hInt y (L y)).const_mul b)) hpt
  simp only [Pi.add_apply] at hm
  rw [hIntegral, integral_add ((hInt x (L x)).const_mul a) ((hInt y (L y)).const_mul b),
    integral_const_mul, integral_const_mul, hNormalize, hNormalize, mul_one, mul_one, hab] at hm
  rw [Real.exp_neg, inv_mul_eq_div] at hm
  have hl : L u ≤ t := (Real.log_le_iff_le_exp (hS u)).mpr (by
    have hh := (div_le_iff₀ (Real.exp_pos t)).mp hm
    simpa only [one_mul] using hh)
  change L u - u ⬝ᵥ μ ≤ a * (L x - x ⬝ᵥ μ) + b * (L y - y ⬝ᵥ μ)
  have huw : u ⬝ᵥ μ = a * (x ⬝ᵥ μ) + b * (y ⬝ᵥ μ) := by
    dsimp [u]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
    rfl
  rw [huw]
  dsimp [t] at hl
  linarith
