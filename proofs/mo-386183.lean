import OMAStatements.S_mo_386183

theorem OMA.solution : type_of% @OMA.S_mo_386183.main := by
  classical
  intro R K _ _ _ _ _ _ π hπ S
  let p := algebraMap R K π
  have hp : p ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hπ.ne_zero
  let f : R →ₗ[R] (K ⧸ S) := S.mkQ.comp (LinearMap.toSpanSingleton R K p⁻¹)
  have hf (a : R) : f a = S.mkQ (algebraMap R K a / p) := by
    simp [f, Algebra.smul_def, div_eq_mul_inv]
  have hmk (x : K) : S.mkQ x = 0 ↔ ∃ a : R, algebraMap R K a = x := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    rfl
  have hker : f.ker = Ideal.span {π} := by
    ext a
    rw [LinearMap.mem_ker, hf, hmk, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, (IsFractionRing.injective R K) ?_⟩
      rw [map_mul, hb]
      exact div_mul_cancel₀ _ hp
    · rintro ⟨b, rfl⟩
      exact ⟨b, by rw [map_mul, mul_div_cancel_right₀ _ hp]⟩
  have hsmul (a : R) (x : K) :
      a • S.mkQ x = S.mkQ (algebraMap R K a * x) := by
    rw [← map_smul, Algebra.smul_def]
  have hrange (x : K ⧸ S) : x ∈ f.range ↔ π • x = 0 := by
    obtain ⟨y, rfl⟩ := S.mkQ_surjective x
    rw [hsmul, hmk]
    constructor
    · rintro ⟨a, hh⟩
      rw [hf] at hh
      have hh' : S.mkQ (algebraMap R K a / p - y) = 0 := by rw [map_sub, hh, sub_self]
      obtain ⟨b, hb⟩ := (hmk _).mp hh'
      refine ⟨a - π * b, ?_⟩
      rw [map_sub, map_mul, hb]
      change algebraMap R K a - p * (algebraMap R K a / p - y) = p * y
      field_simp [hp]
      ring
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [hf, ha, mul_comm p, mul_div_cancel_right₀ _ hp]
  have hdiv (a : R) (ha : a ≠ 0) (x : K ⧸ S) : ∃ y : K ⧸ S, a • y = x := by
    obtain ⟨z, rfl⟩ := S.mkQ_surjective x
    have ha' := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha
    refine ⟨S.mkQ (z / algebraMap R K a), ?_⟩
    rw [hsmul, mul_comm, div_mul_cancel₀ _ ha']
  refine ⟨Module.Baer.injective (fun I g => ?_), f, hker, hrange, ?_⟩
  · obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal I
    have ha' : I = Ideal.span {a} := ha
    have haI : a ∈ I := ha'.symm ▸ Ideal.mem_span_singleton_self a
    by_cases h0 : a = 0
    · refine ⟨0, ?_⟩
      intro x hx
      have hzero : x = 0 := by
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (ha' ▸ hx)
        simpa [h0] using hb.symm
      subst x
      exact (map_zero g).symm
    · obtain ⟨y, hy⟩ := hdiv a h0 (g ⟨a, haI⟩)
      refine ⟨LinearMap.toSpanSingleton R _ y, ?_⟩
      intro x hx
      have hxspan : x ∈ Ideal.span {a} := ha' ▸ hx
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hxspan
      have hsub : (⟨x, hx⟩ : I) = b • (⟨a, haI⟩ : I) := Subtype.ext hb.symm
      rw [hsub, map_smul]
      change x • y = b • g ⟨a, haI⟩
      rw [← hb, mul_smul, hy]
  · intro x hx
    have hpow : ∃ n : ℕ, (π ^ n) • x = 0 := by
      obtain ⟨z, rfl⟩ := S.mkQ_surjective x
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R z
      have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
      obtain ⟨n, hnb⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb' hπ
      obtain ⟨c, hc⟩ := hnb.dvd
      refine ⟨n, ?_⟩
      rw [hsmul, hmk]
      refine ⟨c * a, ?_⟩
      rw [hc, map_mul, map_mul]
      have hbK := (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb'
      field_simp [hbK]
    obtain ⟨n, hn, hsmall⟩ := Nat.findX hpow
    cases n with
    | zero => simp [hx] at hn
    | succ n =>
        refine ⟨π ^ n, fun he => hsmall n (Nat.lt_succ_self n) he, (hrange _).mpr ?_⟩
        rwa [← mul_smul, ← pow_succ']
