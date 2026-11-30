import OMAStatements.S_mo_292406
import Mathlib

open Finset Function OMA.S_mo_292406

private theorem unique_line (a b c x : ℝ × ℝ) (ha : a ≠ x)
    (hb : collinear a b x) (hc : collinear a c x) : collinear a b c := by
  unfold collinear at *
  by_cases h : a.1 = x.1
  · have h2 : x.2 - a.2 ≠ 0 := sub_ne_zero.mpr <| fun he ↦ ha (Prod.ext h he.symm)
    apply mul_right_cancel₀ h2
    linear_combination (c.2 - a.2) * hb - (b.2 - a.2) * hc
  · have h1 : x.1 - a.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    apply mul_right_cancel₀ h1
    linear_combination (c.1 - a.1) * hb - (b.1 - a.1) * hc

theorem OMA.solution : type_of% @OMA.S_mo_292406.main := by
  classical
  intro S N hg
  apply Finset.sum_le_sum
  intro x _
  have hm (p : (ℝ × ℝ) × (ℝ × ℝ)) :
      p ∈ pairsThrough S x ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ collinear p.1 p.2 x := by
    simp only [pairsThrough, mem_filter, mem_product, and_assoc]
  by_cases hx : x ∈ S
  · rw [if_pos hx]
    let f (p : (ℝ × ℝ) × (ℝ × ℝ)) : Bool × (ℝ × ℝ) :=
      if p.1 = x then (true, p.2) else (false, p.1)
    have hxy (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ pairsThrough S x) :
        p.1 = x ∨ p.2 = x := by
      obtain ⟨ha, hb, hd, hc⟩ := (hm p).1 hp
      by_contra! h
      exact hg _ ha _ hb _ hx hd h.1 h.2 hc
    calc
      _ ≤ ((univ : Finset Bool) ×ˢ S.erase x).card := by
        apply card_le_card_of_injOn f
        · intro p hp
          obtain ⟨ha, hb, hd, _⟩ := (hm p).1 hp
          rcases hxy p hp with hh | hh
          · simp [f, hh, hb, Ne.symm (hh ▸ hd)]
          · have hn : p.1 ≠ x := hh ▸ hd
            simp [f, hn, ha]
        · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq ee
          rcases hxy _ hp with ha | hb <;> rcases hxy _ hq with hc | hd
          · simp_all [f]
          · have hcx : c ≠ x := hd ▸ ((hm (c, d)).1 hq).2.2.1
            change a = x at ha
            simp [f, ha, hcx] at ee
          · have hax : a ≠ x := hb ▸ ((hm (a, b)).1 hp).2.2.1
            change c = x at hc
            simp [f, hc, hax] at ee
          · have hax : a ≠ x := hb ▸ ((hm (a, b)).1 hp).2.2.1
            have hcx : c ≠ x := hd ▸ ((hm (c, d)).1 hq).2.2.1
            simp_all [f]
      _ = _ := by simp [Finset.card_erase_of_mem hx]
  · rw [if_neg hx]
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact ((hm p).1 hp).1
    · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq rfl
      obtain ⟨ha, hb, hab, hbx⟩ := (hm (a,b)).1 hp
      obtain ⟨_, hd, had, hdx⟩ := (hm (a,d)).1 hq
      congr 1
      by_contra hbd
      exact hg a ha b hb d hd hab had hbd (unique_line a b d x
        (fun he ↦ hx (he ▸ ha)) hbx hdx)
