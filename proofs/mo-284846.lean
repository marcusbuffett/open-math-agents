import OMAStatements.S_mo_284846

open OMA.S_mo_284846

theorem OMA.solution : type_of% @OMA.S_mo_284846.main := by
  classical
  intro G _ f
  constructor
  · intro hN
    let R := (MonoidAlgebra ℝ G)ᵐᵒᵖ
    let g : Module.End R R := LinearMap.mulRight R (MulOpposite.op f)
    have hpow (n : ℕ) (x : R) : (g ^ n) x = x * (MulOpposite.op f) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ]
        change (x * MulOpposite.op f ^ n) * MulOpposite.op f = _
        rw [mul_assoc]
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN g.iterateKer
    refine ⟨n, fun m hm => Set.ext fun x => ?_⟩
    have h := SetLike.ext_iff.mp (hn m hm).symm (MulOpposite.op x)
    change MulOpposite.op x ∈ LinearMap.ker (g ^ m) ↔
      MulOpposite.op x ∈ LinearMap.ker (g ^ n) at h
    simp only [LinearMap.mem_ker, hpow, ← MulOpposite.op_pow] at h
    change (MulOpposite.op (f ^ m * x) = MulOpposite.op 0 ↔
      MulOpposite.op (f ^ n * x) = MulOpposite.op 0) at h
    simpa only [rightAnnihilator, Set.mem_ofPred_eq, MulOpposite.op_inj] using h
  · intro _ m hm
    let R := MonoidAlgebra ℝ G
    let g : Module.End ℝ R := Algebra.lmul ℝ R f
    have hdim : Module.finrank ℝ R = Fintype.card G :=
      Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℝ)
    have hm' : Module.finrank ℝ R ≤ m := hdim.trans_le hm
    have h := Module.End.ker_pow_eq_ker_pow_finrank_of_le (f := g) hm'
    rw [hdim] at h
    have hpow (n : ℕ) (x : R) : (g ^ n) x = f ^ n * x := by
      change (((Algebra.lmul ℝ R) f) ^ n) x = _
      rw [← map_pow]
      rfl
    ext x
    simpa [rightAnnihilator, LinearMap.mem_ker, hpow] using SetLike.ext_iff.mp h x
