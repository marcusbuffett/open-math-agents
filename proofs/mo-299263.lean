import OMAStatements.S_mo_299263

open scoped InnerProductSpace NNReal

theorem OMA.solution : type_of% @OMA.S_mo_299263.main := by
  intro E _ _ _ A B hA hB
  let K := A ⊓ B
  let D := B ⊓ Kᗮ
  have hK : IsClosed (K : Set E) := hA.inter hB
  have hD : IsClosed (D : Set E) := hB.inter K.isClosed_orthogonal
  let : CompleteSpace A := hA.completeSpace_coe
  let : CompleteSpace K := hK.completeSpace_coe
  let : CompleteSpace D := hD.completeSpace_coe
  let P := Aᗮ.starProjection
  let L := P.comp D.subtypeL
  have hz (v : E) : P v = 0 ↔ v ∈ A := by
    change Aᗮ.starProjection v = 0 ↔ _
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    have hvA : (v : E) ∈ A := (hz v).mp hv
    have hvK : (v : E) ∈ K := ⟨hvA, v.property.1⟩
    have hzero : (v : E) ∈ K ⊓ Kᗮ := ⟨hvK, v.property.2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hzero
    exact Subtype.ext hzero
  have himage (b : E) (hb : b ∈ B) : P b ∈ Set.range L := by
    have hKb := K.starProjection_apply_mem b
    have hD' : b - K.starProjection b ∈ D :=
      ⟨B.sub_mem hb hKb.2, K.sub_starProjection_mem_orthogonal b⟩
    refine ⟨⟨b - K.starProjection b, hD'⟩, ?_⟩
    change P (b - K.starProjection b) = P b
    rw [map_sub, (hz _).mpr hKb.1, sub_zero]
  have hpre : P ⁻¹' Set.range L = ((A ⊔ B : Submodule ℂ E) : Set E) := by
    ext x
    constructor
    · rintro ⟨v, hv⟩
      have ha : x - (v : E) ∈ A := by
        apply (hz _).mp
        rw [map_sub, show P (v : E) = P x from hv, sub_self]
      exact Submodule.mem_sup.mpr ⟨x - v, ha, v, v.property.1, sub_add_cancel _ _⟩
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      change P (a + b) ∈ Set.range L
      rw [map_add, (hz _).mpr ha, zero_add]
      exact himage b hb
  have hrange : Set.range L = ((A ⊔ B : Submodule ℂ E) : Set E) ∩ (Aᗮ : Set E) := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      have hx : L v ∈ Aᗮ := Aᗮ.starProjection_apply_mem v
      refine ⟨?_, hx⟩
      rw [← hpre]
      exact ⟨v, (Submodule.starProjection_eq_self_iff.mpr hx).symm⟩
    · rintro ⟨hx, ho⟩
      rw [← hpre] at hx
      change P x ∈ Set.range L at hx
      rwa [show P x = x from Submodule.starProjection_eq_self_iff.mpr ho] at hx
  constructor
  · intro hsum
    have hclosed : IsClosed (Set.range L) := hrange ▸ hsum.inter A.isClosed_orthogonal
    obtain ⟨k, hk⟩ := L.antilipschitz_of_injective_of_isClosed_range hinj hclosed
    refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
    intro v hvB hvK
    let v' : D := ⟨v, hvB, hvK⟩
    have h : ‖v‖ ≤ (k : ℝ) * ‖P v‖ := by
      simpa [dist_eq_norm, v', L] using hk.le_mul_dist v' 0
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rintro ⟨c, hc, h⟩
    let k : ℝ≥0 := ⟨c, hc.le⟩
    have hk : AntilipschitzWith k L := by
      apply AntilipschitzWith.of_le_mul_dist
      intro x y
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact h (x - y : D) (x - y).property.1 (x - y).property.2
    rw [← hpre]
    exact (hk.isClosed_range L.uniformContinuous).preimage P.continuous
