import OMAStatements.S_mo_272376
import Mathlib

open OMA.S_mo_272376 Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_272376.main := by
  classical
  intro K _ _ r s hs
  let pack (w : Words r s) : Σ n : Fin s, List.Vector (Fin r) n.val :=
    ⟨⟨w.val.length, w.property.2⟩, ⟨w.val, rfl⟩⟩
  have hpack : Function.Injective pack := fun _ _ h ↦
    Subtype.ext (congrArg (fun q : Σ n : Fin s, List.Vector (Fin r) n.val ↦ q.2.val) h)
  let _ : Finite (Words r s) := Finite.of_injective pack hpack
  let _ : Fintype (Words r s) := Fintype.ofFinite _
  let V := Words r s → K
  let N := Fintype.card (Words r s)
  let spanning (g : Fin N → V) : Submodule K V := Submodule.span K (range g)
  have surj : Function.Surjective spanning := by
    intro U
    have hd : Module.finrank K U ≤ N := by
      calc
        _ ≤ Module.finrank K V := Submodule.finrank_le U
        _ = N := by simp [V, N]
    let b := Module.finBasis K U
    let f (i : Fin N) : V := if h : i.val < Module.finrank K U then (b ⟨i.val, h⟩ : V) else 0
    refine ⟨f, le_antisymm ?_ ?_⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.val < Module.finrank K U
      · simp [f, hi]
      · simp [f, hi]
    · have hU : Submodule.span K (range fun i ↦ (b i : V)) = U := by
        have hrange : (range fun i ↦ (b i : V)) = U.subtype '' range b := by
          rw [← range_comp]
          rfl
        rw [hrange, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
      rw [← hU]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨i.val, i.isLt.trans_le hd⟩, by simp [f, i.isLt]⟩
  let _ : Finite (Submodule K V) := Finite.of_surjective spanning surj
  let _ : Finite (Ideals K r s) := Finite.of_injective Subtype.val Subtype.val_injective
  refine ⟨inferInstance, ?_, ?_⟩
  · let T := List.Vector (Fin r) (s - 1)
    let top (t : T) : Words r s :=
      ⟨t.val, by rw [t.property]; omega⟩
    have top_inj : Function.Injective top := fun _ _ h ↦ Subtype.ext (congrArg (fun w : Words r s ↦ w.val) h)
    let supported (B : Set T) : Submodule K V :=
      { carrier := {x | ∀ w, w ∉ top '' B → x w = 0}
        zero_mem' := fun _ _ ↦ rfl
        add_mem' := by intro x y hx hy w hw; change x w + y w = 0; rw [hx w hw, hy w hw, add_zero]
        smul_mem' := by intro a x hx w hw; change a * x w = 0; rw [hx w hw, mul_zero] }
    have annihilated (B : Set T) (x : V) (hx : x ∈ supported B) (a : Fin r) :
        leftStep a x = 0 ∧ rightStep a x = 0 := by
      constructor <;> funext w <;> apply Finset.sum_eq_zero <;> intro v _
      · split
        · rename_i h
          exact hx v (by
            rintro ⟨t, _, rfl⟩
            have hlen := congrArg List.length h
            simp [top, t.property] at hlen
            have := w.property.2
            omega)
        · rfl
      · split
        · rename_i h
          exact hx v (by
            rintro ⟨t, _, rfl⟩
            have hlen := congrArg List.length h
            simp [top, t.property] at hlen
            have := w.property.2
            omega)
        · rfl
    let make (B : Set T) : Ideals K r s := ⟨supported B, fun a x hx ↦ by
      obtain ⟨hl, hr⟩ := annihilated B x hx a
      rw [hl, hr]
      exact ⟨(supported B).zero_mem, (supported B).zero_mem⟩⟩
    have hinj : Function.Injective make := by
      intro B D h
      have hBD : supported B = supported D := congrArg Subtype.val h
      ext t
      have ht (A : Set T) : Pi.single (top t) (1 : K) ∈ supported A ↔ t ∈ A := by
        constructor
        · intro hm
          by_contra hn
          have q := hm (top t) (by rintro ⟨z, hz, e⟩; exact hn ((top_inj e) ▸ hz))
          simp at q
        · intro hm w hw
          have hn : w ≠ top t := fun h ↦ hw ⟨t, hm, h.symm⟩
          simp [Pi.single_eq_of_ne hn]
      rw [← ht B, ← ht D, hBD]
    have hcard : Nat.card (Set T) = 2 ^ (r ^ (s - 1)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_set,
        Fintype.card_congr (Equiv.vectorEquivFin (Fin r) (s - 1))]
      simp
    rw [← hcard]
    exact Nat.card_le_card_of_injective make hinj
  · calc
      _ ≤ Nat.card (Submodule K V) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ ≤ Nat.card (Fin N → V) := Nat.card_le_card_of_surjective spanning surj
      _ = _ := by simp [Nat.card_eq_fintype_card, V, N, pow_mul, pow_two]
