import OMAStatements.S_mo_262524
import Mathlib

open OMA.S_mo_262524

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_262524.main := by
  intro T₁ T₂ hcomm hrange z hz
  let A : Seq 1 →L[ℂ] Seq 1 := algebraMap ℂ _ z - T₁
  let B : Seq 2 →L[ℂ] Seq 2 := algebraMap ℂ _ z - T₂
  have hinj : Function.Injective inclusion := fun _ _ h =>
    Subtype.ext (congrArg (fun y : Seq 2 => (y : ℕ → ℂ)) h)
  have hA (x : Seq 1) : A x = z • x - T₁ x := by
    simp [A, Algebra.algebraMap_eq_smul_one]
  have hB (y : Seq 2) : B y = z • y - T₂ y := by
    simp [B, Algebra.algebraMap_eq_smul_one]
  have hAB (x : Seq 1) : B (inclusion x) = inclusion (A x) := by
    rw [hA, hB, hcomm, map_sub, map_smul]
  have lift {y : Seq 2} {x : Seq 1} (h : z • y = inclusion x) :
      inclusion (z⁻¹ • x) = y := by
    rw [map_smul, ← h, inv_smul_smul₀ hz]
  have invertible : Function.Bijective B ↔ Function.Bijective A := by
    constructor
    · intro h
      constructor
      · intro x x' he
        apply hinj
        apply h.injective
        rw [hAB, hAB, he]
      · intro x
        obtain ⟨y, hy⟩ := h.surjective (inclusion x)
        obtain ⟨a, ha⟩ := hrange y
        have he : z • y = inclusion (x + a) := by
          rw [hB] at hy
          rw [map_add, ha, ← hy, sub_add_cancel]
        refine ⟨z⁻¹ • (x + a), hinj ?_⟩
        rw [← hAB, lift he, hy]
    · intro h
      constructor
      · apply (injective_iff_map_eq_zero B).2
        intro y hy
        obtain ⟨a, ha⟩ := hrange y
        have he : z • y = inclusion a := by
          rw [ha]
          exact sub_eq_zero.mp (by rwa [← hB])
        have hl := lift he
        have hzero : A (z⁻¹ • a) = 0 := by
          apply hinj
          rw [← hAB, hl, hy, map_zero]
        have ha0 := h.injective (hzero.trans (map_zero A).symm)
        rw [← hl, ha0, map_zero]
      · intro y
        obtain ⟨a, ha⟩ := hrange y
        obtain ⟨x, hx⟩ := h.surjective a
        refine ⟨z⁻¹ • (y + inclusion x), ?_⟩
        rw [map_smul, map_add, hAB, hx, ha, hB, sub_add_cancel, inv_smul_smul₀ hz]
  change (¬ IsUnit B) ↔ (¬ IsUnit A)
  simpa only [ContinuousLinearMap.isUnit_iff_bijective] using not_congr invertible
