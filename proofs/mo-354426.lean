import OMAStatements.S_mo_354426
import Mathlib

open Function OMA.S_mo_354426

theorem OMA.solution : type_of% @OMA.S_mo_354426.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G P X _ L R s hL hR hcomm hL1 hR1 hstable hbij p q
    let C (g : G) (x : X) := R g⁻¹ (L g (s x))
    have inj (a b : G) (u v : X) (e : C a u = C b v) : (a, u) = (b, v) := hbij.1 e
    obtain ⟨⟨a, x⟩, hp⟩ := hbij.2 p
    obtain ⟨⟨b, y⟩, hq⟩ := hbij.2 q
    change C a x = p at hp
    change C b y = q at hq
    have rightCoord (g h : G) (v : X) : ∃ w, R h (C g v) = C g w := by
      obtain ⟨w, hw⟩ := hstable (g⁻¹ * h * g) v
      refine ⟨w, ?_⟩
      dsimp [C]
      rw [hR, ← hw, hcomm, hR]
      simp [mul_assoc]
    have leftCoord (g h : G) (v : X) : ∃ w, L h (C g v) = C (h * g) w := by
      obtain ⟨w, hw⟩ := hstable (g⁻¹ * h * g) v
      refine ⟨w, ?_⟩
      dsimp [C]
      rw [hcomm, hL, ← hw, hcomm, hR]
      simp [mul_assoc]
    let h := a * b⁻¹
    obtain ⟨u, hu⟩ := rightCoord a h⁻¹ x
    obtain ⟨v, hv⟩ := leftCoord b h y
    have ha : h * b = a := by simp [h, mul_assoc]
    rw [ha] at hv
    refine ⟨(a, u, v), ⟨h, hp ▸ hu, hq ▸ hv⟩, ?_⟩
    rintro ⟨c, u', v'⟩ ⟨h', hu', hv'⟩
    change R h'⁻¹ p = C c u' at hu'
    change L h' q = C c v' at hv'
    obtain ⟨w, hw⟩ := rightCoord a h'⁻¹ x
    obtain ⟨z, hz⟩ := leftCoord b h' y
    have hc : a = c := congrArg Prod.fst (inj a c w u' (by
      rw [← hw, hp, hu']))
    have hh : h' * b = c := congrArg Prod.fst (inj (h' * b) c z v' (by
      rw [← hz, hq, hv']))
    have he : h' = h := by
      calc
        h' = (h' * b) * b⁻¹ := by simp [mul_assoc]
        _ = h := by rw [hh, ← hc]
    subst c
    subst h'
    have hu'' : u' = u := congrArg Prod.snd (inj a a u' u (by
      rw [← hu', ← hu, hp]))
    have hv'' : v' = v := congrArg Prod.snd (inj a a v' v (by
      rw [← hv', ← hv, hq]))
    simp [hu'', hv'']
  · rintro ⟨u, v, w⟩
    exact ⟨((u, w), (0, v)), by simp [quotientCoordinates]⟩
  · rintro ⟨⟨u, v⟩, ⟨w, x⟩⟩ ⟨⟨u', v'⟩, ⟨w', x'⟩⟩
    simp only [quotientCoordinates, left, right, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, h⟩
      exact ⟨v - v', ⟨rfl, by ring⟩, ⟨by linear_combination -h, rfl⟩⟩
    · rintro ⟨g, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact ⟨rfl, rfl, by ring⟩
  · intro a b hab
    refine ⟨?_, ?_⟩
    · let inv (p : ℂ × ℂ) : ℂ × ℂ :=
        (p.1 - a * ((p.1 + p.2) / (a + b)), (p.1 + p.2) / (a + b))
      refine ⟨by unfold original left right line; fun_prop, inv, by unfold inv; fun_prop, ?_, ?_⟩
      · rintro ⟨g, t⟩
        simp only [inv, original, left, right, line, Prod.mk.injEq]
        constructor <;> field_simp <;> ring
      · rintro ⟨u, v⟩
        simp only [inv, original, left, right, line, Prod.mk.injEq]
        constructor <;> field_simp <;> ring
    · constructor
      · rintro ⟨_, inv, _, _, hr⟩ h
        subst b
        obtain ⟨⟨g, s, t⟩, he⟩ := hr.surjective (0, 0, 1)
        simp only [diagonal, quotientCoordinates, left, right, line, Prod.mk.injEq] at he
        rcases he with ⟨hu, hv, hw⟩
        have : (1 : ℂ) = 0 := by linear_combination hu + hv - hw
        exact one_ne_zero this
      · intro h
        have hdet : b - a ≠ 0 := sub_ne_zero.mpr h.symm
        let inv (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
          let s := (b * p.2.2 - a * (p.1 + p.2.1)) / ((a + b) * (b - a))
          let t := (b * (p.1 + p.2.1) - a * p.2.2) / ((a + b) * (b - a))
          (p.1 - a * s, s, t)
        refine ⟨by unfold diagonal quotientCoordinates left right line; fun_prop,
          inv, by unfold inv; fun_prop, ?_, ?_⟩
        · rintro ⟨g, s, t⟩
          simp only [inv, diagonal, quotientCoordinates, left, right, line, Prod.mk.injEq]
          refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
        · rintro ⟨u, v, w⟩
          simp only [inv, diagonal, quotientCoordinates, left, right, line, Prod.mk.injEq]
          refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
