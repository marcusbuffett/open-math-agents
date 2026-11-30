import OMAStatements.S_mo_394791
import Mathlib

open Set OMA.S_mo_394791

theorem OMA.solution : type_of% @OMA.S_mo_394791.main := by
  intro V _ _ B L hs hInt hEven a
  have ha : a ∈ translated L a := by simp [translated]
  have hsplit (x : V) : x = a + (x - a) := by abel
  have hexpand (y : V) : B (a + y) (a + y) - B a a = 2 * B a y + B y y := by
    simp only [map_add, LinearMap.add_apply]
    rw [hs y a]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h x hx y hy
      obtain ⟨u, hu⟩ := h y hy
      obtain ⟨v, hv⟩ := hInt (x - a) hx y hy
      refine ⟨u + v, ?_⟩
      change B x y = ((u + v : ℤ) : ℚ)
      have he : B (a + (x - a)) y = (u : ℚ) + (v : ℚ) := by
        rw [map_add, LinearMap.add_apply, hu, hv]
      rw [← hsplit x] at he
      simpa only [Int.cast_add] using he
    · exact fun h ↦ h a ha
  · constructor
    · intro h x hx
      obtain ⟨u, hu⟩ := h (x - a) hx
      obtain ⟨v, hv⟩ := hEven (x - a) hx
      refine ⟨u + v, ?_⟩
      have he := hexpand (x - a)
      rw [← hsplit x, hu, hv] at he
      rw [he]
      push_cast
      ring
    · intro h y hy
      have hm : a + y ∈ translated L a := by simpa [translated, add_sub_cancel_left] using hy
      obtain ⟨u, hu⟩ := h (a + y) hm
      obtain ⟨v, hv⟩ := hEven y hy
      rw [hexpand, hv] at hu
      refine ⟨u - v, ?_⟩
      push_cast
      linarith
  · intro b
    constructor
    · intro h
      have hb : b ∈ translated L b := by simp [translated]
      have hb' : b ∈ translated L a := h.symm ▸ hb
      exact hb'
    · intro hb
      ext x
      constructor
      · intro hx
        change x - b ∈ L
        rw [show x - b = (x - a) - (b - a) by abel]
        exact L.sub_mem hx hb
      · intro hx
        change x - a ∈ L
        rw [show x - a = (x - b) + (b - a) by abel]
        exact L.add_mem hx hb
  · intro T hT
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change T y - T a ∈ L
      rw [← map_sub]
      exact (hT _).mpr hy
    · intro hx
      refine ⟨T.symm x, ?_, T.apply_symm_apply x⟩
      change T.symm x - a ∈ L
      apply (hT _).mp
      simpa [translated] using hx
