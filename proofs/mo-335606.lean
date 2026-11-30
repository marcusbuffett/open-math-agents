import OMAStatements.S_mo_335606
import Mathlib

open Set OMA.S_mo_335606

theorem OMA.solution : type_of% @OMA.S_mo_335606.main := by
  classical
  intro n hn
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro S hS hcard
    by_cases h : ∀ a : ZMod 2, ∃ x ∈ S, x.1 = a
    · have hb : boundary S = Sᶜ := by
        ext y
        refine ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, ?_⟩⟩
        obtain ⟨x, hx, hxy⟩ := h (y.1 + 1)
        exact ⟨x, hx, by simp [adjacent, hxy]⟩
      rw [hb]
      have hc := Set.ncard_add_ncard_compl S
      simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card] at hc
      omega
    · push Not at h
      obtain ⟨r, hr⟩ := h
      obtain ⟨x, hx⟩ := hS
      let f (i : ZMod n) : Vertex n := (r, i)
      have hf (i : ZMod n) : f i ∈ boundary S :=
        ⟨fun hi ↦ hr _ hi rfl, x, hx, hr x hx⟩
      have hi : Function.Injective f := fun _ _ he ↦ congrArg Prod.snd he
      have hh := Set.ncard_le_ncard_of_injOn (s := Set.univ) f (fun i _ ↦ hf i) hi.injOn
      simp only [ncard_univ, Nat.card_eq_fintype_card, ZMod.card] at hh
      exact hcard.trans hh
  · intro x y z hxy hyz _
    let excl : Finset (ZMod n) := {y.2, x.2 + z.2 - y.2}
    have hle : excl.card ≤ 2 := by
      dsimp [excl]
      exact (Finset.card_insert_le _ _).trans (by simp)
    have hne : excl ≠ Finset.univ := by
      intro he
      rw [he, Finset.card_univ, ZMod.card] at hle
      omega
    obtain ⟨j, hj⟩ : ∃ j, j ∉ excl := by
      by_contra! hh
      exact hne (Finset.eq_univ_of_forall hh)
    have hj' : j ≠ y.2 ∧ j ≠ x.2 + z.2 - y.2 := by simpa [excl] using hj
    let w : Vertex n := (y.1, j)
    refine ⟨w, fun he ↦ hj'.1 (congrArg Prod.snd he), hxy, hyz, ?_, ?_, ?_⟩
    · abel
    · intro he
      apply hj'.1
      have hh := congrArg Prod.snd he
      change j - x.2 = y.2 - x.2 at hh
      linear_combination hh
    · intro he
      apply hj'.2
      have hh := congrArg Prod.snd he
      change j - x.2 = z.2 - y.2 at hh
      linear_combination hh
