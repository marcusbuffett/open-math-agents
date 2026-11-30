import OMAStatements.S_mo_302412
import Mathlib

open OMA.S_mo_302412

open Set TopologicalSpace
open scoped Topology

private theorem coset_fixed {G : Type} [Group G] (H K : Subgroup G) (g : G) :
    QuotientGroup.mk g ∈ fixedCosets H K ↔ g ∈ transporter H K := by
  constructor <;> intro h k hk
  · have he := h k hk
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at he
    have hinv := H.inv_mem he
    simpa [mul_assoc] using hinv
  · rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    have hinv := H.inv_mem (h k hk)
    simpa [mul_assoc] using hinv

private theorem interior_iff {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H K : Subgroup G) :
    (interior (fixedCosets H K)).Nonempty ↔ (interior (transporter H K)).Nonempty := by
  let q : G → G ⧸ H := QuotientGroup.mk
  have hpre : q ⁻¹' fixedCosets H K = transporter H K := by
    ext g
    exact coset_fixed H K g
  rw [← hpre, ← QuotientGroup.isOpenQuotientMap_mk.isOpenMap.preimage_interior_eq_interior_preimage
    QuotientGroup.continuous_mk]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨g, hx⟩
  · rintro ⟨g, hg⟩
    exact ⟨q g, hg⟩

private abbrev P := Equiv.Perm (Fin 3)

local instance : TopologicalSpace P := ⊥
local instance : DiscreteTopology P := ⟨rfl⟩

private abbrev G := P × (ℕ → P)

private def stabilizerAtZero : Subgroup G where
  carrier := {g | g.1 0 = 0 ∧ g.2 = 1}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro a b ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩
    change a.1 (b.1 0) = 0 ∧ a.2 * b.2 = 1
    simp [ha₁, ha₂, hb₁, hb₂]
  inv_mem' := by
    rintro a ⟨ha₁, ha₂⟩
    change a.1.symm 0 = 0 ∧ a.2⁻¹ = 1
    exact ⟨a.1.symm_apply_eq.mpr ha₁.symm, by simp [ha₂]⟩

theorem OMA.solution : type_of% @OMA.S_mo_302412.main := by
  classical
  refine ⟨fun H K => interior_iff H K, ?_⟩
  have hswap : (Equiv.swap (1 : Fin 3) 2 : P) ≠ 1 := by
    intro he
    have hh := congrArg (fun p : P => p 1) he
    simp at hh
  let flags (n : ℕ) : G := (1, fun i => if i = n then Equiv.swap 1 2 else 1)
  have : Infinite G := Infinite.of_injective flags (by
    intro n m he
    by_contra hnm
    have hh := congrArg (fun g : G => g.2 n) he
    simp [flags, hnm] at hh
    )
  let H := stabilizerAtZero
  have hH : IsClosed (H : Set G) := by
    have hp : IsClosed {p : P | p 0 = 0} := by
      simpa only [compl_compl] using (isOpen_discrete ({p : P | p 0 = 0}ᶜ)).isClosed_compl
    have hq : IsClosed ({1} : Set (ℕ → P)) := isClosed_singleton
    exact (hp.preimage (continuous_fst : Continuous (Prod.fst : G → P))).inter
      (hq.preimage continuous_snd)
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, H, H, hH, ?_, hH, ?_, ?_⟩
  · rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    have hc (p : G) : p⁻¹ * g * p ∈ H := by
      simpa using hg p⁻¹
    apply Prod.ext
    · apply Equiv.Perm.ext
      intro i
      let p : G := (Equiv.swap 0 i, 1)
      have h := (hc p).1
      change p.1.symm (g.1 (p.1 0)) = 0 at h
      have h' : g.1 (p.1 0) = p.1 0 := p.1.symm_apply_eq.mp h
      simpa [p, Equiv.swap_apply_left] using h'
    · exact (hc 1).2.trans (by simp)
  · intro he
    have hm : ((Equiv.swap 1 2 : P), (1 : ℕ → P)) ∈ H := by
      change Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ (1 : ℕ → P) = 1
      exact ⟨Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), rfl⟩
    rw [he, Subgroup.mem_bot] at hm
    exact hswap (congrArg Prod.fst hm)
  · apply (interior_iff H H).mpr
    let U : Set G := {g | g.1 0 = 0}
    have hopen : IsOpen U := (isOpen_discrete {p : P | p 0 = 0}).preimage continuous_fst
    have hsub : U ⊆ transporter H H := by
      intro g hg k hk
      change g.1 0 = 0 at hg
      change g.1.symm (k.1 (g.1 0)) = 0 ∧ g.2⁻¹ * k.2 * g.2 = 1
      rw [hg, hk.1, hk.2]
      exact ⟨g.1.symm_apply_eq.mpr hg.symm, by simp⟩
    exact ⟨1, interior_maximal hsub hopen rfl⟩
