import OMAStatements.S_mo_327841

open OMA.S_mo_327841

theorem OMA.solution : type_of% @OMA.S_mo_327841.main := by
  intro G V _ _ _ _ _ ρ _ H r hr
  classical
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Subsingleton.elim _ _
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let A : G → Module.End ℂ V := fun g => ∑ h : H, ρ (g * h * g⁻¹)
  have same (g g' : G) (hg : (g : G ⧸ H) = g') : A g = A g' := by
    let h : H := ⟨g⁻¹ * g', QuotientGroup.eq.mp hg⟩
    have hg' : g' = g * (h : G) := by simp [h]
    dsimp [A]
    rw [hg']
    calc
      _ = ∑ x : H, ρ (g * ((MulAut.conj h x : H) : G) * g⁻¹) :=
        (Equiv.sum_comp (MulAut.conj h).toEquiv
          (fun x : H => ρ (g * x * g⁻¹))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        simp [MulAut.conj_apply, mul_assoc]
  have affine (k : G) : (∑ q : G ⧸ H, A (k * r q)) = ∑ q : G ⧸ H, A (r q) := by
    calc
      _ = ∑ q : G ⧸ H, A (r (k • q)) := by
        apply Finset.sum_congr rfl
        intro q _
        apply same
        rw [hr]
        change k • (r q : G ⧸ H) = k • q
        rw [hr]
      _ = _ := Equiv.sum_comp (MulAction.toPerm k) (fun q => A (r q))
  let B := ρ.asAlgebraHom (cosetAverage H r)
  have hB : B = (Nat.card H : ℂ)⁻¹ • ∑ q : G ⧸ H, A (r q) := by
    simp [B, A, cosetAverage]
  have conjB (k : G) : ρ k * B * ρ k⁻¹ = B := by
    rw [hB, mul_smul_comm, smul_mul_assoc]
    nth_rw 2 [← affine k]
    congr 1
    simp only [A, Finset.mul_sum, Finset.sum_mul, mul_inv_rev, map_mul, mul_assoc]
  have commute (k : G) : B * ρ k = ρ k * B := by
    calc
      B * ρ k = (ρ k * B * ρ k⁻¹) * ρ k := congrArg (· * ρ k) (conjB k).symm
      _ = ρ k * B := by rw [mul_assoc (ρ k * B), ← map_mul, inv_mul_cancel, map_one, mul_one]
  let f : Representation.IntertwiningMap ρ ρ := ⟨B, commute⟩
  obtain ⟨s, hs⟩ :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 f
  have hscalar : B = s • (1 : Module.End ℂ V) := by
    have he := congrArg Representation.IntertwiningMap.toLinearMap hs
    rw [Algebra.algebraMap_eq_smul_one] at he
    exact he.symm
  have htr : LinearMap.trace ℂ V B =
      (H.index : ℂ) * (Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) : ℂ) := by
    have hn : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
    let _ : Invertible (Nat.card H : ℂ) := invertibleOfNonzero hn
    have hdim := Representation.card_inv_mul_sum_char_eq_finrank (ρ.comp H.subtype)
    have traceA (g : G) : LinearMap.trace ℂ V (A g) =
        ∑ h : H, Representation.character (ρ.comp H.subtype) h := by
      dsimp [A]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro h _
      change ρ.character (g * h * g⁻¹) = ρ.character h
      exact ρ.char_conj h g
    rw [hB, map_smul, map_sum]
    simp only [traceA, smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hi : H.index = Fintype.card (G ⧸ H) :=
      H.index_eq_card.trans (Nat.card_eq_fintype_card (α := G ⧸ H))
    rw [hi, ← hdim]
    ring
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  have hcoef : s = (H.index : ℂ) *
      (Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) : ℂ) / Module.finrank ℂ V := by
    apply (eq_div_iff hdim).2
    simpa [hscalar, smul_eq_mul] using htr
  exact hscalar.trans (congrArg (· • (1 : Module.End ℂ V)) hcoef)
