import OMAStatements.S_mo_312486
import Mathlib

open scoped TensorProduct
open LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_312486.main := by
  intro k A _ _ _
  let N : Submodule k A := k ∙ (1 : A)
  let μ := LinearMap.mul' k A
  let Q := N.mkQ.lTensor A
  let s := (TensorProduct.mk k A A).flip 1
  have hs (a : A) : μ (s a) = a := by simp [μ, s]
  have hQ (a : A) : Q (s a) = 0 := by
    have h : N.mkQ (1 : A) = 0 :=
      Submodule.Quotient.mk_eq_zero N |>.mpr (Submodule.mem_span_singleton_self 1)
    simp [Q, s, h]
  let p : A ⊗[k] A →ₗ[k] A ⊗[k] A := LinearMap.id - s.comp μ
  have hp (a : A) : p (s a) = 0 := by simp [p, hs]
  have hkill : p.comp (N.subtype.lTensor A) = 0 := by
    apply TensorProduct.ext'
    intro a b
    have hb : b.val ∈ k ∙ (1 : A) := b.property
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb
    rw [LinearMap.comp_apply, lTensor_tmul, Submodule.subtype_apply, ← hc,
      TensorProduct.tmul_smul, map_smul]
    change c • p (s a) = 0
    simp [hp]
  let F := Q.comp μ.ker.subtype
  have hF : Function.Bijective F := by
    constructor
    · apply (LinearMap.ker_eq_bot.mp ?_)
      apply le_antisymm _ bot_le
      intro x hx
      have hxQ : x.val ∈ LinearMap.ker Q := hx
      rw [show LinearMap.ker Q = LinearMap.range (N.subtype.lTensor A) from
        lTensor_mkQ A N] at hxQ
      obtain ⟨y, hy⟩ := hxQ
      have hpx : p x.val = 0 := by
        simpa only [LinearMap.comp_apply, LinearMap.zero_apply, hy] using
          DFunLike.congr_fun hkill y
      have hμ : μ x.val = 0 := x.property
      have hz : x.val = 0 := by simpa [p, hμ] using hpx
      exact Subtype.ext hz
    · intro z
      obtain ⟨y, hy⟩ := LinearMap.lTensor_surjective A (Submodule.mkQ_surjective N) z
      have hmem : p y ∈ LinearMap.ker μ := by simp [p, hs]
      refine ⟨⟨p y, hmem⟩, ?_⟩
      change Q (p y) = z
      simpa [p, hQ] using hy
  exact ⟨LinearEquiv.ofBijective F hF, fun _ => rfl⟩
