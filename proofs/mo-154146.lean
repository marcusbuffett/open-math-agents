import OMAStatements.S_mo_154146
import Mathlib

open Matrix OMA.S_mo_154146

private theorem semiconj_zpow {X Y : Type*} {d : Equiv.Perm X} {T : Equiv.Perm Y}
    {g : X → Y} (h : Function.Semiconj g d T) (k : ℤ) :
    Function.Semiconj g (↑(d ^ k : Equiv.Perm X)) (↑(T ^ k : Equiv.Perm Y)) := by
  have hpow (a : Equiv.Perm X) (b : Equiv.Perm Y)
      (hab : Function.Semiconj g a b) (n : ℕ) :
      Function.Semiconj g (↑(a ^ n : Equiv.Perm X)) (↑(b ^ n : Equiv.Perm Y)) := by
    simpa only [Equiv.Perm.coe_pow] using hab.iterate_right n
  cases k with
  | ofNat n => simpa using hpow d T h n
  | negSucc n =>
      have hi : Function.Semiconj g (↑(d⁻¹ : Equiv.Perm X)) (↑(T⁻¹ : Equiv.Perm Y)) := by
        intro x
        apply T.injective
        simpa using (h (d.symm x)).symm
      simpa only [zpow_negSucc, ← inv_pow] using hpow d⁻¹ T⁻¹ hi (n + 1)

theorem OMA.solution : type_of% @OMA.S_mo_154146.main := by
  classical
  intro q A _ _ _ _ hzero hA
  have h0 (u : ℝ → Vector) (hu : Solutions q A u) : u 0 = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hzero
    have he : u 0 = A 0 *ᵥ u 0 := by simpa using hu 0
    simp [Matrix.sub_mulVec, ← he]
  constructor
  · intro hq u
    constructor
    · intro hu
      funext x
      by_cases hx : x = 0
      · simpa [hx] using h0 u hu
      · apply Matrix.mulVec_injective_of_det_ne_zero (hA x hx)
        simpa [hq, h0 u hu] using (hu x).symm
    · rintro rfl x
      simp
  · intro hq d T
    let orbit (x : NonzeroReal) := Set.range fun k : ℤ ↦ (d ^ k) x
    have hx (x : NonzeroReal) : x ∈ orbit x := ⟨0, by simp⟩
    let pick (s : Set NonzeroReal) : NonzeroReal :=
      if hs : s.Nonempty then hs.some else ⟨1, one_ne_zero⟩
    let r (x : NonzeroReal) := pick (orbit x)
    have hr (x : NonzeroReal) : r x ∈ orbit x := by
      have hne : (orbit x).Nonempty := ⟨x, hx x⟩
      simpa only [r, pick, dif_pos hne] using hne.some_mem
    have hback (x : NonzeroReal) : ∃ k : ℤ, (d ^ k) (r x) = x := by
      obtain ⟨k, hk⟩ := hr x
      refine ⟨-k, ?_⟩
      rw [← hk, ← Equiv.Perm.mul_apply, ← _root_.zpow_add]
      simp
    have hinv (x : NonzeroReal) : r (d x) = r x := by
      have he : orbit (d x) = orbit x := by
        ext y
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨k + 1, by dsimp; rw [_root_.zpow_add_one, Equiv.Perm.mul_apply]⟩
        · rintro ⟨k, rfl⟩
          exact ⟨k - 1, by dsimp; rw [_root_.zpow_sub_one, Equiv.Perm.mul_apply]; simp⟩
      exact congrArg pick he
    have hproj : Function.Semiconj Prod.fst T d := fun _ ↦ rfl
    refine ⟨r, hback, hinv, fun u ↦ ⟨?_, ?_⟩⟩
    · intro hu
      let g : NonzeroReal → NonzeroReal × Vector := fun x ↦ (x, u x)
      have hg : Function.Semiconj g d T := by
        intro x
        exact Prod.ext rfl (hu x)
      refine ⟨h0 u hu, fun x ↦ u x, fun x k hk ↦ ?_⟩
      exact congrArg Prod.snd (hk ▸ semiconj_zpow hg k (r x))
    · rintro ⟨hu0, b, hb⟩ x
      by_cases hx0 : x = 0
      · simp [hx0, hu0]
      · let y : NonzeroReal := ⟨x, hx0⟩
        obtain ⟨k, hk⟩ := hback y
        have hkd : (d ^ (k + 1)) (r (d y)) = d y := by
          rw [hinv, add_comm k 1, _root_.zpow_one_add, Equiv.Perm.mul_apply, hk]
        have hy := hb y k hk
        have hyd := hb (d y) (k + 1) hkd
        rw [hinv, add_comm k 1, _root_.zpow_one_add, Equiv.Perm.mul_apply] at hyd
        have hp := semiconj_zpow hproj k (r y, b (r y))
        rw [hk] at hp
        change u (d y : ℝ) = A (y : ℝ) *ᵥ u y
        rw [hyd, hy]
        change A (((T ^ k) (r y, b (r y))).1 : ℝ) *ᵥ ((T ^ k) (r y, b (r y))).2 =
          A (y : ℝ) *ᵥ ((T ^ k) (r y, b (r y))).2
        rw [hp]
