import OMAStatements.S_mo_409999

open OMA.S_mo_409999
open scoped BigOperators

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_409999.main := by
  intro k Z A _ _ _ _ _ _ _ hinj χ
  let p := RingHom.ker χ.toRingHom
  have : p.IsPrime := RingHom.ker_isPrime χ.toRingHom
  constructor
  · apply (Module.mem_support_iff_nontrivial_residueField_tensorProduct
      (M := A) (⟨p, inferInstance⟩ : PrimeSpectrum Z)).mp
    refine Module.mem_support_iff_exists_annihilator.mpr ⟨1, ?_⟩
    intro z hz
    have hzero : algebraMap Z A z = 0 := by
      rw [Submodule.mem_annihilator_span_singleton] at hz
      simpa [Algebra.smul_def] using hz
    have hz' : z = 0 := hinj (hzero.trans (map_zero (algebraMap Z A)).symm)
    exact hz' ▸ p.zero_mem
  · intro z
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.algebraMap_residueField_eq_zero]
    change χ (z - algebraMap k Z (χ z)) = 0
    simp
