import OMAStatements.S_mo_41645
import Mathlib

open OMA.S_mo_41645

private theorem existsPrimitive {R : Type*} [Ring R] [IsDomain R]
    [IsNoetherianRing R] (S : Subring R)
    (reflect : ∀ s : S, IsUnit (s : R) → IsUnit s)
    (x : R) (hx : x ≠ 0) :
    ∃ (s : S) (y : R), (s : R) * y = x ∧ LeftPrimitive S y := by
  let I (z : R) : Submodule R R := Submodule.span R {z}
  have inductionStep : ∀ J : Submodule R R,
      ∀ z : R, I z = J → z ≠ 0 →
        ∃ (s : S) (y : R), (s : R) * y = z ∧ LeftPrimitive S y := by
    intro J
    induction J using WellFoundedGT.induction with
    | ind J ih =>
      intro z hJ hz
      by_cases h : LeftPrimitive S z
      · exact ⟨1, z, one_mul z, h⟩
      · classical
        simp only [LeftPrimitive, not_forall] at h
        obtain ⟨s, y, hy, hsu⟩ := h
        have hy0 : y ≠ 0 := by
          intro e
          exact hz (by simpa [e] using hy.symm)
        have hlt : I z < I y := by
          refine lt_of_le_not_ge ?_ ?_
          · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
              (Submodule.mem_span_singleton.mpr ⟨(s : R), hy⟩)
          · intro hle
            obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
              ((Submodule.span_singleton_le_iff_mem _ _).mp hle)
            change a * z = y at ha
            have has : a * (s : R) = 1 := by
              apply mul_right_cancel₀ hy0
              rw [mul_assoc, hy, ha, one_mul]
            have hsa : (s : R) * a = 1 := by
              apply mul_left_cancel₀ (show a ≠ 0 by aesop)
              rw [← mul_assoc, has, one_mul, mul_one]
            exact hsu (reflect s ⟨⟨s, a, hsa, has⟩, rfl⟩)
        obtain ⟨t, w, hw, hwprim⟩ := ih (I y) (hJ ▸ hlt) y rfl hy0
        refine ⟨s * t, w, ?_, hwprim⟩
        change ((s : R) * (t : R)) * w = z
        rw [mul_assoc, hw, hy]
  exact inductionStep (I x) x rfl hx

theorem OMA.solution : type_of% @OMA.S_mo_41645.main := by
  intro R _ _ _ S _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    constructor
    · intro s hs
      obtain ⟨a, y, hay, hy⟩ := (h 1 one_ne_zero).1
      obtain ⟨u, hu⟩ := hs
      apply hy s ((↑u⁻¹ : R) * y)
      rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
    · intro s t x hx hs ht
      obtain ⟨y, hy⟩ := hs
      obtain ⟨z, hz⟩ := ht
      have hy0 : y ≠ 0 := by
        intro e
        exact hx (by simp [hy, e])
      have hz0 : z ≠ 0 := by
        intro e
        exact hx (by simp [hz, e])
      obtain ⟨a, v, hav, hv⟩ := (h y hy0).1
      obtain ⟨b, w, hbw, hw⟩ := (h z hz0).1
      have hsa : ((s * a : S) : R) * v = x := by
        change ((s : R) * (a : R)) * v = x
        rw [mul_assoc, hav, ← hy]
      have htb : ((t * b : S) : R) * w = x := by
        change ((t : R) * (b : R)) * w = x
        rw [mul_assoc, hbw, ← hz]
      obtain ⟨u, hu, _⟩ := (h x hx).2 (s * a) (t * b) v w hsa htb hv hw
      refine ⟨t * b, ⟨a * u, ?_⟩, dvd_mul_right t b, ⟨w, htb.symm⟩⟩
      rw [hu, mul_assoc]
  · rintro ⟨reflect, covers⟩ x hx
    refine ⟨existsPrimitive S reflect x hx, ?_⟩
    intro s t y z hsy htz hy hz
    obtain ⟨u, ⟨a, ha⟩, ⟨b, hb⟩, ⟨w, hw⟩⟩ :=
      covers s t x hx ⟨y, hsy.symm⟩ ⟨z, htz.symm⟩
    have hs0 : (s : R) ≠ 0 := by
      intro e
      exact hx (by rw [← hsy, e, zero_mul])
    have ht0 : (t : R) ≠ 0 := by
      intro e
      exact hx (by rw [← htz, e, zero_mul])
    have haw : (a : R) * w = y := by
      apply mul_left_cancel₀ hs0
      rw [← mul_assoc, ← Subring.coe_mul, ← ha, ← hw, hsy]
    have hbw : (b : R) * w = z := by
      apply mul_left_cancel₀ ht0
      rw [← mul_assoc, ← Subring.coe_mul, ← hb, ← hw, htz]
    obtain ⟨a', rfl⟩ := hy a w haw
    obtain ⟨b', rfl⟩ := hz b w hbw
    let c : Sˣ := a' * b'⁻¹
    have heq : t = s * (c : S) := by
      change t = s * ((a' : S) * (↑b'⁻¹ : S))
      rw [← mul_assoc, ← ha, hb, mul_assoc, Units.mul_inv, mul_one]
    refine ⟨c, heq, mul_left_cancel₀ hs0 ?_⟩
    rw [hsy, ← mul_assoc, ← Subring.coe_mul, ← heq, htz]
  · constructor
    · intro h
      have primOne : LeftPrimitive S 1 := by
        obtain ⟨a, y, hay, hy⟩ := (h 1).1
        intro s z hsz
        apply hy s (z * y)
        rw [← mul_assoc, hsz, one_mul]
      apply eq_top_iff.mpr
      intro x _
      obtain ⟨s, y, hsy, hy⟩ := (h x).1
      obtain ⟨u, _, hu⟩ := (h 0).2 0 0 y 1 (by simp) (by simp) hy primOne
      have hyMem : y ∈ S := by
        rw [hu, mul_one]
        exact (u : S).property
      exact hsy ▸ S.mul_mem s.property hyMem
    · intro h
      subst S
      let lift (x : R) : (⊤ : Subring R) := ⟨x, by simp⟩
      have primOne : LeftPrimitive (⊤ : Subring R) 1 := by
        intro s y hsy
        have hys : y * (s : R) = 1 := by
          apply mul_left_cancel₀ (show (s : R) ≠ 0 by aesop)
          rw [← mul_assoc, hsy, one_mul, mul_one]
        exact ⟨⟨s, lift y, Subtype.ext hsy, Subtype.ext hys⟩, rfl⟩
      intro x
      refine ⟨⟨lift x, 1, mul_one x, primOne⟩, ?_⟩
      intro s t y z hsy htz hy hz
      obtain ⟨a, ha⟩ := hy (lift y) 1 (mul_one y)
      obtain ⟨b, hb⟩ := hz (lift z) 1 (mul_one z)
      have hay : ((a : (⊤ : Subring R)) : R) = y := congrArg Subtype.val ha
      have hbz : ((b : (⊤ : Subring R)) : R) = z := congrArg Subtype.val hb
      let u := a * b⁻¹
      have hu : u * b = a := by simp [u, mul_assoc]
      have hright : ((u : (⊤ : Subring R)) : R) * z = y := by
        rw [← hbz, ← Subring.coe_mul, ← Units.val_mul, hu, hay]
      refine ⟨u, Subtype.ext ?_, hright.symm⟩
      change (t : R) = (s : R) * ((u : (⊤ : Subring R)) : R)
      apply mul_right_cancel₀ (show z ≠ 0 from hbz ▸ (b.isUnit.map (⊤ : Subring R).subtype).ne_zero)
      rw [htz, mul_assoc, hright, hsy]
