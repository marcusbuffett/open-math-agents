import OMAStatements.S_mo_285694

open OMA.S_mo_285694
open scoped BigOperators

private noncomputable def fixedEquiv (n C : ℕ) (σ : Equiv.Perm (Fin n)) :
    MulAction.fixedBy (Coloring n C) σ ≃
      (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Edge n) → Fin C) where
  toFun f := Quotient.lift f.val (by
    intro e d h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.property
    have hf : f.val ∈ MulAction.fixedBy (Coloring n C) σ := f.property
    have hfixed := MulAction.mem_fixedBy.mp (MulAction.mem_fixedBy_zpow hf (-k))
    have he := congrFun hfixed d
    change f.val ((σ ^ (-k))⁻¹ • d) = f.val d at he
    rw [zpow_neg, inv_inv] at he
    change g.val • d = e at hg
    rwa [hk, hg] at he)
  invFun F := ⟨fun e => F (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)) e), by
    apply MulAction.mem_fixedBy.mpr
    funext e
    change F (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)) (σ⁻¹ • e)) = F (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) (Edge n)) e)
    apply congrArg F
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    refine MulAction.mem_orbit_iff.mpr ⟨⟨σ⁻¹, ?_⟩, rfl⟩
    exact Subgroup.mem_zpowers_iff.mpr ⟨-1, zpow_neg_one _⟩⟩
  left_inv f := by
    apply Subtype.ext
    rfl
  right_inv F := by
    funext e
    refine Quotient.inductionOn e fun _ => rfl

private theorem countCycles_eq (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    countCycles n σ = edgeCycles n σ := by
  classical
  let H := Subgroup.zpowers σ
  let O := MulAction.orbitRel.Quotient H (Edge n)
  let : Fintype O := Fintype.ofFinite _
  let (τ : H) : Fintype (MulAction.fixedBy (Edge n) τ) := Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H (Edge n)
  rw [countCycles, edgeCycles]
  simp only [← Nat.card_eq_fintype_card] at h
  change (∑ τ : H, Nat.card (MulAction.fixedBy (Edge n) τ)) / Nat.card H = Nat.card O
  rw [h, Nat.mul_div_cancel]
  exact Nat.card_pos

theorem OMA.solution : type_of% @OMA.S_mo_285694.main := by
  intro n C
  classical
  let G := Equiv.Perm (Fin n)
  let O := MulAction.orbitRel.Quotient G (Coloring n C)
  let : Finite (Coloring n C) := inferInstanceAs (Finite (Edge n → Fin C))
  let : Fintype O := Fintype.ofFinite _
  let (σ : G) : Fintype (MulAction.fixedBy (Coloring n C) σ) := Fintype.ofFinite _
  have hc (σ : G) : Fintype.card (MulAction.fixedBy (Coloring n C) σ) = C ^ edgeCycles n σ := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (fixedEquiv n C σ), Nat.card_fun,
      Nat.card_fin, edgeCycles]
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Coloring n C)
  simp only [hc, ← Nat.card_eq_fintype_card, G, Nat.card_perm, Nat.card_fin] at h
  simp only [countCycles_eq]
  rw [h, Nat.mul_div_cancel]
  exact Nat.factorial_pos n
