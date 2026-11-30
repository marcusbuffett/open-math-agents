import OMAStatements.S_mo_375627
import Mathlib

open OMA.S_mo_375627

open Submodule

private def tails (n : ℕ) : Ideal SequenceRing where
  carrier := {f | ∀ i < n, f i = 0}
  zero_mem' := by simp
  add_mem' hf hg i hi := by simp [hf i hi, hg i hi]
  smul_mem' a f hf i hi := by simp [hf i hi]

private theorem nonArtinian : ¬ IsArtinianRing SequenceRing := by
  classical
  intro h
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
    (R := SequenceRing) (M := SequenceRing)
    (⟨tails, fun m n hmn f hf i hi => hf i (hi.trans_le hmn)⟩ :
      ℕ →o (Submodule SequenceRing SequenceRing)ᵒᵈ)
  have he : tails n = tails (n + 1) := hn (n + 1) (by omega)
  let f : SequenceRing := fun i => if i = n then 1 else 0
  have hf : f ∈ tails n := fun i hi => if_neg hi.ne
  rw [he] at hf
  have hz : f n = 0 := hf n (by omega)
  simp [f] at hz

private theorem ideal_idempotent (I : Ideal SequenceRing) : IsIdempotentElem I := by
  refine le_antisymm Ideal.mul_le_left ?_
  intro f hf
  let g : SequenceRing := fun i => (f i)⁻¹
  have he : f * (f * g) = f := by
    ext i
    change f i * (f i * (f i)⁻¹) = f i
    by_cases hz : f i = 0 <;> simp [hz]
  rw [← he]
  exact Ideal.mul_mem_mul hf (I.mul_mem_right g hf)

private theorem projective_completion {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Projective R M] (I : Ideal R) (hf : I.FG)
    (hi : IsIdempotentElem I) : Module.Projective R (AdicCompletion I M) := by
  obtain ⟨e, he, hspan⟩ := (I.isIdempotentElem_iff_of_fg hf).mp hi
  let f : M →ₗ[R] M := (1 - e) • LinearMap.id
  have hk : (I ^ 1 • ⊤ : Submodule R M) ≤ f.ker := by
    rw [pow_one, hspan, ideal_span_singleton_smul]
    rintro x ⟨y, hy, rfl⟩
    change (1 - e) • e • y = 0
    rw [← mul_smul, sub_mul, one_mul, he.eq, sub_self, zero_smul]
  have hp (n : ℕ) : I ^ (n + 1) = I := by
    induction n with
    | zero => exact pow_one _
    | succ n ih => rw [pow_succ, ih, hi.eq]
  let ev := AdicCompletion.eval I M 1
  have hinj : Function.Injective ev := by
    intro a b hab
    apply AdicCompletion.ext
    intro n
    cases n with
    | zero =>
      rw [← AdicCompletion.transitionMap_comp_eval_apply I M (show 0 ≤ 1 by omega) a,
        ← AdicCompletion.transitionMap_comp_eval_apply I M (show 0 ≤ 1 by omega) b]
      exact congrArg _ hab
    | succ n =>
      have eq : (I ^ (n + 1) • ⊤ : Submodule R M) = I ^ 1 • ⊤ := by rw [hp, pow_one]
      have fac :
          Function.Injective (AdicCompletion.transitionMap I M (show 1 ≤ n + 1 by omega)) := by
        intro x y hxy
        induction x using Quotient.inductionOn' with | _ x
        induction y using Quotient.inductionOn' with | _ y
        change (I ^ 1 • ⊤ : Submodule R M).mkQ x =
          (I ^ 1 • ⊤ : Submodule R M).mkQ y at hxy
        change (I ^ (n + 1) • ⊤ : Submodule R M).mkQ x =
          (I ^ (n + 1) • ⊤ : Submodule R M).mkQ y
        rw [← sub_eq_zero, ← map_sub, mkQ_apply, Submodule.Quotient.mk_eq_zero, eq]
        rw [← sub_eq_zero, ← map_sub, mkQ_apply, Submodule.Quotient.mk_eq_zero] at hxy
        exact hxy
      apply fac
      simpa only [AdicCompletion.transitionMap_comp_eval_apply, ev, AdicCompletion.eval_apply] using hab
  let s := AdicCompletion.of I M
  let i := ((I ^ 1 • ⊤ : Submodule R M).liftQ f hk).comp ev
  refine Module.Projective.of_split i s ?_
  apply LinearMap.ext
  intro a
  apply hinj
  obtain ⟨x, hx⟩ := (I ^ 1 • ⊤ : Submodule R M).mkQ_surjective (ev a)
  change ev (s (((I ^ 1 • ⊤ : Submodule R M).liftQ f hk) (ev a))) = ev a
  rw [← hx, mkQ_apply, liftQ_apply]
  change (I ^ 1 • ⊤ : Submodule R M).mkQ ((1 - e) • x) =
    (I ^ 1 • ⊤ : Submodule R M).mkQ x
  rw [sub_smul, one_smul, map_sub]
  have hz : (I ^ 1 • ⊤ : Submodule R M).mkQ (e • x) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [pow_one]
    exact smul_mem_smul (by rw [hspan]; exact Submodule.mem_span_singleton_self e) mem_top
  rw [hz, sub_zero]

theorem OMA.solution : type_of% @OMA.S_mo_375627.main := by
  refine ⟨nonArtinian, ?_⟩
  intro I hI M _ _ _
  exact projective_completion I hI (ideal_idempotent I)
