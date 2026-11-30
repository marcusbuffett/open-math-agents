import OMAStatements.S_mo_76525

theorem OMA.solution : type_of% @OMA.S_mo_76525.main := by
  intro p _ G _ _ _ x
  let A := MonoidAlgebra (ZMod p) G
  let b := MonoidAlgebra.basis G (ZMod p)
  let : Module.Finite (ZMod p) A := Module.Finite.of_basis b
  let : Module.Free (ZMod p) A := Module.Free.of_basis b
  let mul := Algebra.lmul (ZMod p) A
  have matrix_det (a : A) :
      (Matrix.of fun g h : G => a.coeff (g * h⁻¹)).det =
        LinearMap.det (mul a) := by
    rw [← LinearMap.det_toMatrix b]
    congr 1
    ext g h
    rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply]
    change a.coeff (g * h⁻¹) = MonoidAlgebra.coeff (a * MonoidAlgebra.single h 1) g
    rw [MonoidAlgebra.coeff_mul_single_apply, mul_one]
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  constructor
  · intro hx y
    rw [matrix_det]
    obtain ⟨z, hz⟩ := hx y
    have hz0 : z * y * x + z - 1 = 0 := hz
    have he : z * (y * x + 1) = 1 := by
      rw [mul_add, ← mul_assoc, mul_one]
      exact sub_eq_zero.mp hz0
    have he' : mul z * mul (y * x + 1) = 1 := calc
      _ = mul (z * (y * x + 1)) := (map_mul mul z (y * x + 1)).symm
      _ = 1 := by rw [he, map_one]
    have hd := congrArg (fun f : Module.End (ZMod p) A => LinearMap.det f) he'
    change LinearMap.det (mul z * mul (y * x + 1)) = LinearMap.det 1 at hd
    rw [map_mul LinearMap.det, map_one LinearMap.det] at hd
    intro h
    rw [h, mul_zero] at hd
    exact zero_ne_one hd
  · intro hx y
    have hd := hx y
    rw [matrix_det] at hd
    have hu : IsUnit (y * x + 1) := Algebra.lmul_isUnit_iff.mp
      ((LinearMap.isUnit_iff_isUnit_det (mul (y * x + 1))).mpr (isUnit_iff_ne_zero.mpr hd))
    obtain ⟨u, hu⟩ := hu
    refine ⟨(↑u⁻¹ : A), ?_⟩
    have he : (↑u⁻¹ : A) * (y * x + 1) = 1 := by rw [← hu, Units.inv_mul]
    rw [mul_add, ← mul_assoc, mul_one] at he
    change (↑u⁻¹ : A) * y * x + ↑u⁻¹ - 1 = 0
    exact sub_eq_zero.mpr he
