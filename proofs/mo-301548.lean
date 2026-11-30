import OMAStatements.S_mo_301548

open QuaternionAlgebra
open scoped Quaternion

theorem OMA.solution : type_of% @OMA.S_mo_301548.main := by
  intro K _ _ a b u v _ N hN
  let transform (x : ℍ[K,a,1,b * N]) : ℍ[K,a,1,b] :=
    ⟨x.re, x.imI, u * x.imJ + a * v * x.imK, v * x.imJ + (u + v) * x.imK⟩
  let hom : ℍ[K,a,1,b * N] →ₐ[K] ℍ[K,a,1,b] :=
    { toFun := transform
      map_one' := by ext <;> simp [transform]
      map_zero' := by ext <;> simp [transform]
      map_mul' := by
        rintro ⟨p₀, p₁, p₂, p₃⟩ ⟨q₀, q₁, q₂, q₃⟩
        ext <;> simp [transform, N] <;> ring
      map_add' := by
        intro p q
        ext <;> simp [transform] <;> ring
      commutes' := by
        intro r
        ext <;> simp [transform, QuaternionAlgebra.algebraMap_eq] }
  refine ⟨AlgEquiv.ofBijective hom ⟨?_, ?_⟩⟩
  · intro x y h
    change transform x = transform y at h
    have hj := congrArg imJ h
    have hk := congrArg imK h
    dsimp [transform] at hj hk
    have hj' : N * (x.imJ - y.imJ) = 0 := by
      dsimp [N]
      linear_combination (u + v) * hj - (a * v) * hk
    have hk' : N * (x.imK - y.imK) = 0 := by
      dsimp [N]
      linear_combination u * hk - v * hj
    have hr : x.re = y.re := congrArg (fun q : ℍ[K,a,1,b] => q.re) h
    have hi : x.imI = y.imI := congrArg (fun q : ℍ[K,a,1,b] => q.imI) h
    exact QuaternionAlgebra.ext hr hi
      (sub_eq_zero.mp ((mul_eq_zero.mp hj').resolve_left hN))
      (sub_eq_zero.mp ((mul_eq_zero.mp hk').resolve_left hN))
  · intro y
    refine ⟨⟨y.re, y.imI, ((u + v) * y.imJ - a * v * y.imK) / N,
      (u * y.imK - v * y.imJ) / N⟩, ?_⟩
    change transform _ = y
    ext
    · rfl
    · rfl
    · dsimp [transform]
      field_simp
      dsimp [N]
      ring
    · dsimp [transform]
      field_simp
      dsimp [N]
      ring
