import OMAStatements.S_mo_435903

open OMA.S_mo_435903
open scoped BigOperators

open Matrix

private def coeff : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![diagonal ![1, 0, 1], diagonal ![0, 1, 1]]

private def target : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![0, 1; 1, 0], !![0, 2; 2, 0]]

private def trialX (t : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![-t, -t, t; 1, 2, 0]

private noncomputable def trialY (t : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, -(1 / t); 1, -(2 / t); 1, 0]

private lemma loss_trial (t : ℝ) (ht : t ≠ 0) :
    loss coeff target (trialX t) (trialY t) = 17 / t ^ 2 := by
  simp [loss, coeff, target, trialX, trialY, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.mul_apply]
  field_simp [ht]
  ring

private lemma loss_ne_zero (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Y : Matrix (Fin 3) (Fin 2) ℝ) : loss coeff target X Y ≠ 0 := by
  intro h
  have hxy (i j k : Fin 2) : (X * coeff i * Y) j k = target i j k := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        sq_nonneg ((X * coeff i * Y - target i) j k))).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Finset.sum_nonneg fun k _ =>
        sq_nonneg ((X * coeff i * Y - target i) j k))).mp hi j (Finset.mem_univ j)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => sq_nonneg ((X * coeff i * Y - target i) j k))).mp hj k (Finset.mem_univ k)
    have hz : ((X * coeff i * Y - target i) j k) = 0 := by nlinarith
    exact sub_eq_zero.mp hz
  let Z (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k => X j i * Y i k
  have hz (i : Fin 3) : (Z i).det = 0 := by rw [det_fin_two]; simp only [Z, of_apply]; ring
  have h0 : Z 0 = target 0 - Z 2 := by
    ext j k
    have he := hxy 0 j k
    simp [coeff, Fin.sum_univ_succ, Matrix.mul_apply, diagonal_apply] at he
    simpa [Z, Matrix.sub_apply] using eq_sub_of_add_eq he
  have h1 : Z 1 = target 1 - Z 2 := by
    ext j k
    have he := hxy 1 j k
    simp [coeff, Fin.sum_univ_succ, Matrix.mul_apply, diagonal_apply] at he
    simpa [Z, Matrix.sub_apply] using eq_sub_of_add_eq he
  have ha := hz 0
  have hb := hz 1
  have hc := hz 2
  rw [h0] at ha
  rw [h1] at hb
  simp [target, det_fin_two, Matrix.sub_apply] at ha hb
  rw [det_fin_two] at hc
  linarith only [ha, hb, hc]

theorem OMA.solution : type_of% @OMA.S_mo_435903.main := by
  refine ⟨2, 3, 2, 2, coeff, target, ?_, ?_⟩
  · intro i j k h
    fin_cases i <;> simp [coeff, diagonal_apply_ne _ h]
  · rintro ⟨X, Y, h⟩
    have hpos : 0 < loss coeff target X Y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => sq_nonneg _) (Ne.symm (loss_ne_zero X Y))
    let t := 1 + 17 / loss coeff target X Y
    have ht : 0 < t := by dsimp [t]; positivity
    have hlt : 17 / t ^ 2 < loss coeff target X Y := by
      rw [div_lt_iff₀ (sq_pos_of_pos ht)]
      have ht₂ : 1 < t := by dsimp [t]; linarith [div_pos (by norm_num : (0 : ℝ) < 17) hpos]
      have hmul : t * loss coeff target X Y = loss coeff target X Y + 17 := by
        dsimp [t]
        field_simp [hpos.ne']

      nlinarith [mul_pos (sub_pos.mpr ht₂) (mul_pos ht hpos)]
    exact (not_lt_of_ge (h (trialX t) (trialY t))) ((loss_trial t ht.ne').trans_lt hlt)
