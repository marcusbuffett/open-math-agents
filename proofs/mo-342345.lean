import OMAStatements.S_mo_342345

open OMA.S_mo_342345

private noncomputable def exponent {V : Type} (T : SimpleGraph V) (c : V) :
    TreeGroup T →* Multiplicative ℤ := by
  classical
  let a (v : V) : Multiplicative ℤ := if v = c then Multiplicative.ofAdd 1 else 1
  apply PresentedGroup.toGroup (f := a)
  rintro r ⟨u, v, _, rfl⟩
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [mul_right_comm, mul_assoc (a u), mul_inv_cancel, mul_one, mul_inv_cancel]

private theorem exponent_vertex {V : Type} (T : SimpleGraph V) (c : V) :
    exponent T c (PresentedGroup.of c) = Multiplicative.ofAdd 1 := by
  classical
  simp [exponent]

theorem OMA.solution : type_of% @OMA.S_mo_342345.main := by
  classical
  intro V T _ c M A _ _ g n hn s hs m hm
  let E := (exponent T c).comp M.subtype
  have hE : (E s).toAdd = (n : ℤ) := by
    change (exponent T c (s : TreeGroup T)).toAdd = _
    have hg : exponent T c (g * (PresentedGroup.of c : TreeGroup T) ^ n * g⁻¹) =
        exponent T c g * (Multiplicative.ofAdd (1 : ℤ)) ^ n * (exponent T c g)⁻¹ := by
      simp only [map_mul, map_pow, map_inv, exponent_vertex]
    rw [hs, hg]
    change (exponent T c g).toAdd + n • (1 : ℤ) + (-(exponent T c g).toAdd) = _
    simp
  let d := n * m
  have hd : 0 < d := Nat.mul_pos hn (by omega)
  let : NeZero d := ⟨hd.ne'⟩
  let F : TreeGroup T →* Multiplicative (ZMod d) :=
    ((Int.castRingHom (ZMod d)).toAddMonoidHom.toMultiplicative).comp (exponent T c)
  let K := F.ker
  let H := K.comap M.subtype
  have hmem (x : M) : x ∈ H ↔ (d : ℤ) ∣ (E x).toAdd := by
    change ((E x).toAdd : ZMod d) = 0 ↔ _
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have hp (k : ℤ) : (E (s ^ k)).toAdd = k * (n : ℤ) := by
    rw [map_zpow]
    change k • (E s).toAdd = _
    rw [hE, zsmul_eq_mul]
    rfl
  have hpm (k : ℤ) : s ^ k ∈ H ↔ (m : ℤ) ∣ k := by
    rw [hmem, hp]
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast [d]
    rw [mul_comm (n : ℤ) (m : ℤ)]
    exact mul_dvd_mul_iff_right hn'
  have hpow : s ^ m ∈ H := by
    rw [← zpow_natCast]
    exact (hpm _).mpr dvd_rfl
  have hfinite (B : Subgroup (TreeGroup T)) : (K.comap B.subtype).FiniteIndex := by
    change (F.comp B.subtype).ker.FiniteIndex
    infer_instance
  have hsout : s ∉ H := by
    intro h
    have h₁ : s ^ (1 : ℤ) ∈ H := by simpa using h
    have h₂ := (hpm _).mp h₁
    obtain ⟨k, hk⟩ := h₂
    have hm' : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    by_cases hkn : k ≤ 0
    · nlinarith
    · nlinarith
  have hK (k : ℕ) :
      (PresentedGroup.of c : TreeGroup T) ^ k ∈ K ↔ (d : ℤ) ∣ (k : ℤ) := by
    change (((exponent T c ((PresentedGroup.of c : TreeGroup T) ^ k)).toAdd : ℤ) :
      ZMod d) = 0 ↔ _
    rw [map_pow, exponent_vertex]
    change ((k • (1 : ℤ) : ℤ) : ZMod d) = 0 ↔ _
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd (k : ℤ) d
  refine ⟨K, H, hpow, inferInstance, rfl, hfinite A, ?_, (hK _).mpr dvd_rfl,
    hfinite M, hsout, ?_, ?_⟩
  · intro hc
    have hm1 : (m : ℤ) ∣ 1 := (hpm 1).mp (hmem _ |>.mpr (by
      rw [hp, one_mul]
      exact (hK n).mp hc))
    exact hsout (by simpa using (hpm 1).mpr hm1)
  · ext x
    constructor
    · rintro ⟨hxH, hx⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      obtain ⟨l, rfl⟩ := (hpm k).mp hxH
      exact Subgroup.mem_zpowers_iff.mpr ⟨l, by rw [← zpow_natCast s m, ← zpow_mul]⟩
    · intro hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      refine ⟨H.zpow_mem hpow _, Subgroup.mem_zpowers_iff.mpr ⟨(m : ℤ) * k, ?_⟩⟩
      rw [← zpow_natCast s m, ← zpow_mul]
  · have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    let f (x : H) : ℤ := (E x.val).toAdd / (d : ℤ)
    have hf (x : H) : f x * (d : ℤ) = (E x.val).toAdd :=
      Int.ediv_mul_cancel ((hmem x.val).mp x.property)
    let e : H →* Multiplicative ℤ :=
      { toFun := fun x => Multiplicative.ofAdd (f x)
        map_one' := by simp [f]
        map_mul' := by
          intro x y
          change f (x * y) = f x + f y
          apply mul_right_cancel₀ hd'
          rw [hf, add_mul, hf, hf]
          change (E (x.val * y.val)).toAdd = _
          rw [map_mul]
          rfl }
    refine ⟨e, ?_⟩
    change f ⟨s ^ m, hpow⟩ = 1
    apply mul_right_cancel₀ hd'
    rw [hf, one_mul]
    change (E (s ^ m)).toAdd = _
    rw [← zpow_natCast, hp]
    simp [d, mul_comm]
