import OMAStatements.S_mo_385762
import Mathlib

open OMA.S_mo_385762

open InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_385762.main := by
  intro X H _ _ _ feature _ R κ δ η hR hκ S hS Q hQ
  classical
  let Ball := {f : H // ‖f‖ ≤ R}
  have hκ₀ (x : X) : 0 ≤ κ := (norm_nonneg _).trans (hκ x)
  have hsample (f : Ball) (s : S) : |value feature f s| ≤ κ * R :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hκ s) f.2 (norm_nonneg _) (hκ₀ s))
  have hchoose (f : Ball) (s : S) : ∃ q : Q, |value feature f s - q| ≤ η := by
    obtain ⟨q, hq, he⟩ := hQ _ (hsample f s)
    exact ⟨⟨q, hq⟩, he⟩
  choose code hcode using hchoose
  let used : Finset (S → Q) := Finset.univ.filter fun a => ∃ f : Ball, code f = a
  have hused (a : used) : ∃ f : Ball, code f = a := (Finset.mem_filter.mp a.2).2
  choose representative hrep using hused
  let centers := used.attach.image fun a => (representative a : H)
  refine ⟨centers, ?_, ?_, ?_⟩
  · calc
      centers.card ≤ used.card := (Finset.card_image_le).trans_eq Finset.card_attach
      _ ≤ (Finset.univ : Finset (S → Q)).card := Finset.card_filter_le _ _
      _ = Q.card ^ S.card := by simp
  · intro g hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    exact (representative a).2
  · intro f hf
    let u : Ball := ⟨f, hf⟩
    let a : used := ⟨code u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, rfl⟩⟩
    let v := representative a
    refine ⟨v, Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩, ?_⟩
    intro x
    obtain ⟨s, hs, hdist⟩ := hS x
    let y : S := ⟨s, hs⟩
    have he : code v y = code u y := congrFun (hrep a) y
    have huv : |value feature u s - value feature v s| ≤ 2 * η := by
      have h₁ := hcode u y
      have h₂ := hcode v y
      rw [he] at h₂
      rw [show value feature (u : H) s - value feature (v : H) s =
        (value feature u s - (code u y : ℝ)) - (value feature v s - (code u y : ℝ)) by ring]
      exact (abs_sub _ _).trans (by linarith)
    have hnear (w : Ball) : |value feature w x - value feature w s| ≤ δ * R := by
      have hδ : 0 ≤ δ := (norm_nonneg _).trans hdist
      rw [value, value, ← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hdist w.2 (norm_nonneg _) hδ)
    have h₁ := hnear u
    have h₂ := hnear v
    change |value feature u x - value feature v x| ≤ _
    rw [show value feature (u : H) x - value feature (v : H) x =
      ((value feature u x - value feature u s) + (value feature u s - value feature v s)) -
      (value feature v x - value feature v s) by ring]
    exact (abs_sub _ _).trans (by
      have htri := abs_add_le (value feature u x - value feature u s)
        (value feature u s - value feature v s)
      linarith)
