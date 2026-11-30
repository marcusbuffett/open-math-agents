import OMAStatements.S_mo_199537
import Mathlib

open MvPolynomial OMA.S_mo_199537

private noncomputable def parameter : Parameters := 1 + X 0

private noncomputable def augment (x : SymmetricFunctions) : SymmetricFunctions :=
  x - C (constantCoeff x)

private theorem const_augment (x : SymmetricFunctions) : constantCoeff (augment x) = 0 := by
  simp [augment]

private noncomputable def product (x y : SymmetricFunctions) : SymmetricFunctions :=
  x * y + C (parameter - 1) * (augment x * augment y)

private theorem const_product (x y : SymmetricFunctions) :
    constantCoeff (product x y) = constantCoeff x * constantCoeff y := by
  simp [product, const_augment]

private theorem augment_add (x y : SymmetricFunctions) :
    augment (x + y) = augment x + augment y := by
  simp [augment]
  ring

private theorem augment_smul (r : Parameters) (x : SymmetricFunctions) :
    augment (r • x) = r • augment x := by
  simp [augment, MvPolynomial.smul_eq_C_mul, mul_sub]

private noncomputable def family :
    SymmetricFunctions →ₗ[Parameters] SymmetricFunctions →ₗ[Parameters] SymmetricFunctions where
  toFun x :=
    { toFun := product x
      map_add' := fun y z => by simp [product, augment_add]; ring
      map_smul' := fun r y => by
        unfold product
        rw [augment_smul]
        simp only [MvPolynomial.smul_eq_C_mul, RingHom.id_apply]
        ring }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change product (x + y) z = product x z + product y z
    simp [product, augment_add]
    ring
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    change product (r • x) z = r • product x z
    unfold product
    rw [augment_smul]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring

private theorem spec_origin (x y : SymmetricFunctions) :
    atOrigin (product x y) = atOrigin x * atOrigin y := by
  simp [atOrigin, product, parameter]

private noncomputable def atMinusOne : SymmetricFunctions →+* MvPolynomial ℕ ℤ :=
  MvPolynomial.map (MvPolynomial.eval fun i : Fin 2 => if i = 0 then (-1 : ℤ) else 0)

private theorem spec_parameter :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (-1 : ℤ) else 0) parameter = 0 := by
  simp [parameter]

theorem OMA.solution : type_of% @OMA.S_mo_199537.main := by
  constructor
  · refine ⟨family, ⟨?_, ?_, ?_, spec_origin⟩, ?_⟩
    · intro x y
      change product x y = product y x
      unfold product
      ring
    · intro x y z
      change product (product x y) z = product x (product y z)
      change
        product x y * z + C (parameter - 1) * (augment (product x y) * augment z) =
        x * product y z + C (parameter - 1) * (augment x * augment (product y z))
      simp only [augment, const_product, map_mul]
      unfold product augment
      ring
    · intro x
      change product 1 x = x
      simp [product, augment]
    · rintro ⟨e, hunit, hprod⟩
      have killAug (x : SymmetricFunctions) (hx : constantCoeff x = 0) :
          atMinusOne (e x) = 0 := by
        have hp : family x x = parameter • (x * x) := by
          change product x x = _
          simp [product, augment, hx, MvPolynomial.smul_eq_C_mul]
          ring
        have hs := congrArg atMinusOne (hprod x x)
        rw [hp, e.map_smul] at hs
        simp [atMinusOne, MvPolynomial.smul_eq_C_mul, spec_parameter] at hs
        exact hs
      have econst (r : Parameters) : e (C r) = C r := by
        rw [show C r = r • (1 : SymmetricFunctions) by simp [MvPolynomial.smul_eq_C_mul],
          e.map_smul, hunit]
      obtain ⟨p, hp⟩ := e.surjective (X 0)
      have hadd : p = augment p + C (constantCoeff p) := by simp [augment]
      have he : e p = e (augment p) + C (constantCoeff p) := by
        conv_lhs => rw [hadd]
        rw [e.map_add, econst]
      have hs := congrArg atMinusOne (hp.symm.trans he)
      rw [map_add, killAug (augment p) (const_augment p), zero_add] at hs
      have hc := congrArg (fun q : MvPolynomial ℕ ℤ => q.coeff (Finsupp.single 0 1)) hs
      rw [show atMinusOne (X 0) = X 0 by simp [atMinusOne],
        show atMinusOne (C (constantCoeff p)) =
          C ((eval fun i : Fin 2 => if i = 0 then (-1 : ℤ) else 0) (constantCoeff p)) by
          simp [atMinusOne], coeff_X, coeff_C] at hc
      have hne : (0 : ℕ →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro heq
        have hz := congrArg (fun m : ℕ →₀ ℕ => m 0) heq
        simp at hz
      simp [hne] at hc
  · intro μ e₁ e₂ h₁ h₂ hn
    let compare : SymmetricFunctions →ₐ[Parameters] SymmetricFunctions :=
      { toFun := fun x => e₂ (e₁.symm x)
        map_one' := by
          calc
            e₂ (e₁.symm 1) = e₂ (e₁.symm (e₁ 1)) := by rw [h₁.1]
            _ = 1 := by rw [e₁.symm_apply_apply, h₂.1]
        map_zero' := by simp
        map_add' := by simp
        map_mul' x y := by
          have h := h₁.2 (e₁.symm x) (e₁.symm y)
          rw [e₁.apply_symm_apply, e₁.apply_symm_apply] at h
          rw [← h, e₁.symm_apply_apply, h₂.2]
        commutes' r := by
          change e₂ (e₁.symm (C r)) = C r
          have hc : ∀ e : SymmetricFunctions ≃ₗ[Parameters] SymmetricFunctions,
              e 1 = 1 → e (C r) = C r := by
            intro e he
            rw [show C r = r • (1 : SymmetricFunctions) by simp [MvPolynomial.smul_eq_C_mul],
              e.map_smul, he]
          calc
            e₂ (e₁.symm (C r)) = e₂ (e₁.symm (e₁ (C r))) := by rw [hc e₁ h₁.1]
            _ = C r := by rw [e₁.symm_apply_apply, hc e₂ h₂.1] }
    have hc : compare = AlgHom.id Parameters SymmetricFunctions := by
      apply MvPolynomial.algHom_ext
      intro n
      change e₂ (e₁.symm (X n)) = X n
      rw [hn, e₂.apply_symm_apply]
    apply LinearEquiv.ext
    intro x
    have h := DFunLike.congr_fun hc (e₁ x)
    change e₂ (e₁.symm (e₁ x)) = e₁ x at h
    simpa using h.symm
