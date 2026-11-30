import OMAStatements.S_mo_240144

open OMA.S_mo_240144
open scoped BigOperators

open Polynomial

private theorem noLift {B : Type} [CommRing B] [Algebra K B] (d : B → B)
    (π : B →ₐ[K] K[X]) (x : B) (hx : π x = X) (hd : ∀ a, π (d a) = 0) :
    ¬ DiskLift B d := by
  rintro ⟨A, _, _, δ, φ, hsurj, _, hcomm, hexact⟩
  obtain ⟨u, hu⟩ := hsurj x
  have h2 : (2 : A) = 0 := by
    have hz : (2 : K) = 0 := by decide
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap K A) hz
  have hcycle : δ (u * u) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, ← two_mul, h2, zero_mul]
  obtain ⟨c, b, hb⟩ := hexact _ hcycle
  have he := congrArg (fun a => π (φ a)) hb
  change π (φ (u * u)) = π (φ (algebraMap K A c + δ b)) at he
  simp only [map_mul, map_add, AlgHom.commutes, hu, hx, hcomm, hd, add_zero] at he
  have h0 := congrArg (Polynomial.eval (0 : K)) he
  have h1 := congrArg (Polynomial.eval (1 : K)) he
  simp at h0 h1
  have : (0 : K) = 1 := h0.trans h1.symm
  exact zero_ne_one this

theorem OMA.solution : type_of% @OMA.S_mo_240144.main := by
  constructor
  · apply noLift strictDifferential (TrivSqZeroExt.fstHom K K[X] K[X])
      (TrivSqZeroExt.inl X)
    · rfl
    · intro a
      rfl
  · let π : GradedDisk →ₐ[K] K[X] :=
      MvPolynomial.aeval fun i : Bool => if i then 0 else X
    apply noLift gradedDifferential π (MvPolynomial.X false)
    · simp [π]
    · intro a
      simp [π, gradedDifferential]
