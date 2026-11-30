import OMAStatements.S_mo_208746
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208746.main := by
  intro G _ _ d _
  constructor
  · rintro ⟨E, _, _, π, _, _, k, hk, ρ, g, v, hv⟩
    cases k with
    | zero => exact (hv (Subsingleton.elim _ _)).elim
    | succ k => omega
  · intro hd
    let S := Equiv.Perm (Fin 3)
    let π : S × G →* G := MonoidHom.snd S G
    have hs : Function.Surjective π := fun g => ⟨(1, g), rfl⟩
    let s : S := Equiv.swap 0 1
    let t : S := Equiv.swap 1 2
    have hnoncentral : ¬ π.ker ≤ Subgroup.center (S × G) := by
      intro hc
      have h := (Subgroup.mem_center_iff.mp (hc (show (s, 1) ∈ π.ker by rfl))) (t, 1)
      have hst := congrArg (fun x : S × G => x.1 (0 : Fin 3)) h
      change (t * s) 0 = (s * t) 0 at hst
      exact (show ¬ (t * s) 0 = (s * t) 0 by decide) hst
    let sign := Equiv.Perm.sign.comp (MonoidHom.fst S G)
    let scalars : S × G →* ℂ :=
      (Int.castRingHom ℂ).toMonoidHom.comp ((Units.coeHom ℤ).comp sign)
    let ρ : Representation ℂ (S × G) (Fin 1 → ℂ) :=
      (Algebra.lsmul ℂ ℂ (Fin 1 → ℂ)).toRingHom.toMonoidHom.comp scalars
    refine ⟨S × G, inferInstance, inferInstance, π, hs, hnoncentral, 1, hd, ρ,
      (s, 1), fun _ => 1, ?_⟩
    intro h
    have h0 := congr_fun h (0 : Fin 1)
    change (↑(Equiv.Perm.sign s) : ℤ) |> fun z => (z : ℂ) * 1 = 1 at h0
    rw [show Equiv.Perm.sign s = -1 from Equiv.Perm.sign_swap (by decide)] at h0
    norm_num at h0
