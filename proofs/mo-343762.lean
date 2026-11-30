import OMAStatements.S_mo_343762
import Mathlib

open OMA.S_mo_343762

open scoped unitInterval
open Set

private def tent (t : ℝ) : ℝ :=
  max 0 (min (4*t) (2-4*t)) + max 0 (min (8*t-4) (8-8*t))

private theorem tent₁ {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1/4) : tent t = 4*t := by
  unfold tent
  rw [min_eq_left (by linarith : 4*t ≤ 2-4*t), max_eq_right (by linarith : 0 ≤ 4*t),
    min_eq_left (by linarith : 8*t-4 ≤ 8-8*t), max_eq_left (by linarith : 8*t-4 ≤ 0)]
  ring

private theorem tent₂ {t : ℝ} (h₀ : 1/4 ≤ t) (h₁ : t ≤ 1/2) : tent t = 2-4*t := by
  unfold tent
  rw [min_eq_right (by linarith : 2-4*t ≤ 4*t), max_eq_right (by linarith : 0 ≤ 2-4*t),
    min_eq_left (by linarith : 8*t-4 ≤ 8-8*t), max_eq_left (by linarith : 8*t-4 ≤ 0)]
  ring

private theorem tent₃ {t : ℝ} (h₀ : 1/2 ≤ t) (h₁ : t ≤ 3/4) : tent t = 8*t-4 := by
  unfold tent
  rw [min_eq_right (by linarith : 2-4*t ≤ 4*t), max_eq_left (by linarith : 2-4*t ≤ 0),
    min_eq_left (by linarith : 8*t-4 ≤ 8-8*t), max_eq_right (by linarith : 0 ≤ 8*t-4)]
  ring

private theorem tent₄ {t : ℝ} (h₀ : 3/4 ≤ t) (h₁ : t ≤ 1) : tent t = 8-8*t := by
  unfold tent
  rw [min_eq_right (by linarith : 2-4*t ≤ 4*t), max_eq_left (by linarith : 2-4*t ≤ 0),
    min_eq_right (by linarith : 8-8*t ≤ 8*t-4), max_eq_right (by linarith : 0 ≤ 8-8*t)]
  ring

private theorem tent_bounds (t : I) :
    tent t ∈ Icc (0 : ℝ) 2 ∧ (tent t = 2 → (t : ℝ) = 3/4) := by
  have h₀ := t.property.1
  have h₁ := t.property.2
  by_cases h : (t : ℝ) ≤ 1/4
  · rw [tent₁ h₀ h]
    exact ⟨⟨by linarith, by linarith⟩, by intro he; linarith⟩
  by_cases h' : (t : ℝ) ≤ 1/2
  · rw [tent₂ (by linarith) h']
    exact ⟨⟨by linarith, by linarith⟩, by intro he; linarith⟩
  by_cases h'' : (t : ℝ) ≤ 3/4
  · rw [tent₃ (by linarith) h'']
    exact ⟨⟨by linarith, by linarith⟩, by intro he; linarith⟩
  · rw [tent₄ (by linarith) h₁]
    exact ⟨⟨by linarith, by linarith⟩, by intro he; linarith⟩

private theorem regularTent (reverse : Bool) :
    RegularPath (fun t => tent (if reverse then 1 - (t : ℝ) else (t : ℝ))) := by
  intro a b hab
  have ha := a.property
  have hb := b.property
  have hab' : (a : ℝ) < b := hab
  have aux (u v : I) (huv : u < v) : ∃ i j : I, i ∈ Icc u v ∧ j ∈ Icc u v ∧ tent i ≠ tent j := by
    have hu : (0 : ℝ) ≤ u := u.property.1
    have hv : (v : ℝ) ≤ 1 := v.property.2
    have hlt : (u : ℝ) < v := huv
    have make (d : ℝ) (hud : (u : ℝ) < d) (hd : d ≤ 1) :
        ∃ j : I, u < j ∧ j ≤ v ∧ (j : ℝ) ≤ d := by
      let s : ℝ := min v d
      have hj : (u : ℝ) < s := lt_min hlt hud
      exact ⟨⟨s, le_trans hu hj.le, le_trans (min_le_right _ _) hd⟩, hj,
        show s ≤ (v : ℝ) from min_le_left _ _, min_le_right _ _⟩
    refine ⟨u, ?_⟩
    have hU : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
    by_cases h1 : (u : ℝ) < 1/4
    · obtain ⟨j, hj, hjv, hjd⟩ := make _ h1 (by norm_num)
      have hj' : (u : ℝ) < j := hj
      refine ⟨j, hU, ⟨hj.le, hjv⟩, ?_⟩
      rw [tent₁ hu h1.le, tent₁ (le_trans hu hj'.le) hjd]
      linarith
    by_cases h2 : (u : ℝ) < 1/2
    · obtain ⟨j, hj, hjv, hjd⟩ := make _ h2 (by norm_num)
      have hj' : (u : ℝ) < j := hj
      refine ⟨j, hU, ⟨hj.le, hjv⟩, ?_⟩
      rw [tent₂ (by linarith) h2.le, tent₂ (by linarith) hjd]
      linarith
    by_cases h3 : (u : ℝ) < 3/4
    · obtain ⟨j, hj, hjv, hjd⟩ := make _ h3 (by norm_num)
      have hj' : (u : ℝ) < j := hj
      refine ⟨j, hU, ⟨hj.le, hjv⟩, ?_⟩
      rw [tent₃ (by linarith) h3.le, tent₃ (by linarith) hjd]
      linarith
    · refine ⟨v, hU, ⟨huv.le, le_rfl⟩, ?_⟩
      rw [tent₄ (by linarith) (by linarith), tent₄ (by linarith) hv]
      linarith
  cases reverse
  · obtain ⟨i, j, hi, hj, h⟩ := aux a b hab
    by_cases he : tent i = tent a
    · exact ⟨j, hj, by simpa [he] using h.symm⟩
    · exact ⟨i, hi, he⟩
  · obtain ⟨i, j, hi, hj, h⟩ :=
        aux (unitInterval.symm b) (unitInterval.symm a) (by
          change 1 - (b : ℝ) < 1 - (a : ℝ)
          linarith)
    have reflect (t : I) (ht : t ∈ Icc (unitInterval.symm b) (unitInterval.symm a)) :
        unitInterval.symm t ∈ Icc a b := by
      obtain ⟨h₁, h₂⟩ := ht
      show (a : ℝ) ≤ 1 - (t : ℝ) ∧ 1 - (t : ℝ) ≤ b
      change 1 - (b : ℝ) ≤ (t : ℝ) at h₁
      change (t : ℝ) ≤ 1 - (a : ℝ) at h₂
      constructor <;> linarith
    by_cases he : tent i = tent (1 - (a : ℝ))
    · refine ⟨unitInterval.symm j, reflect j hj, ?_⟩
      change tent (1 - (1 - (j : ℝ))) ≠ tent (1 - (a : ℝ))
      rw [sub_sub_cancel, ← he]
      exact h.symm
    · refine ⟨unitInterval.symm i, reflect i hi, ?_⟩
      change tent (1 - (1 - (i : ℝ))) ≠ tent (1 - (a : ℝ))
      rwa [sub_sub_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_343762.main := by
  let p : C(I, ℝ) := ⟨fun t => tent t, by unfold tent; fun_prop⟩
  let q : C(I, ℝ) := ⟨fun t => p (unitInterval.symm t), p.continuous.comp
    unitInterval.continuous_symm⟩
  have ends : p 0 = p 1 := by
    change tent 0 = tent 1
    norm_num [tent]
  have values (r s : ℝ) (hr : r ∈ Icc 0 2) (hs : s ∈ Icc 0 2)
      (hrs : ¬ (r = 2 ∧ s = 2)) : ∃ a b : I, a < b ∧ p a = r ∧ p b = s := by
    refine ⟨⟨(r+4)/8, by constructor <;> linarith [hr.1, hr.2]⟩,
      ⟨(8-s)/8, by constructor <;> linarith [hs.1, hs.2]⟩, ?_, ?_, ?_⟩
    · change (r+4)/8 < (8-s)/8
      by_contra! h
      exact hrs ⟨by linarith [hr.2, hs.2], by linarith [hr.2, hs.2]⟩
    · change tent ((r+4)/8) = r
      rw [tent₃ (by linarith [hr.1]) (by linarith [hr.2])]
      ring
    · change tent ((8-s)/8) = s
      rw [tent₄ (by linarith [hs.2]) (by linarith [hs.1])]
      ring
  have strictRev (a b : I) (h : a < b) : unitInterval.symm b < unitInterval.symm a := by
    change (a : ℝ) < b at h
    change 1 - (b : ℝ) < 1 - (a : ℝ)
    linarith
  have notBoth (a b : I) (h : a ≠ b) : ¬ (p a = 2 ∧ p b = 2) := by
    rintro ⟨ha, hb⟩
    exact h (Subtype.ext ((tent_bounds a).2 ha |>.trans ((tent_bounds b).2 hb).symm))
  refine ⟨p, q, regularTent false, regularTent true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change p 0 = p (unitInterval.symm 0)
    simpa using ends
  · change p 1 = p (unitInterval.symm 1)
    simpa using ends.symm
  · change Set.range p = Set.range (p ∘ unitInterval.symm)
    rw [range_comp, unitInterval.symm_bijective.surjective.range_eq, image_univ]
  · intro y
    exact ⟨{
      toFun := fun t => ⟨unitInterval.symm t, by simpa [q] using t.property⟩
      invFun := fun t => ⟨unitInterval.symm t, t.property⟩
      left_inv := fun t => Subtype.ext (unitInterval.symm_symm t)
      right_inv := fun t => Subtype.ext (unitInterval.symm_symm t) }⟩
  · intro a b hab
    obtain ⟨x, y, hxy, hx, hy⟩ :=
      values (p b) (p a) (tent_bounds b).1 (tent_bounds a).1 (notBoth b a hab.ne.symm)
    exact ⟨unitInterval.symm y, unitInterval.symm x, strictRev x y hxy,
      by simpa [q] using hy, by simpa [q] using hx⟩
  · intro a b hab
    exact values (q a) (q b) (tent_bounds (unitInterval.symm a)).1
      (tent_bounds (unitInterval.symm b)).1
      (notBoth _ _ (strictRev a b hab).ne.symm)
  · rintro ⟨e, he, hpq⟩
    let m : I := ⟨1/2, by norm_num, by norm_num⟩
    let l : I := ⟨1/4, by norm_num, by norm_num⟩
    let r : I := ⟨3/4, by norm_num, by norm_num⟩
    have hQl : q l = 2 := by change tent (1 - 1/4) = 2; norm_num [tent]
    obtain ⟨t, ht⟩ := e.surjective l
    have hpt : p t = 2 := by rw [hpq, ht, hQl]
    have htr : t = r := Subtype.ext ((tent_bounds t).2 hpt)
    have hEm : e m < l := by
      rw [← ht, htr]
      exact he (by change (1:ℝ)/2 < 3/4; norm_num)
    have hEm0 : (0 : ℝ) < (e m : ℝ) :=
      lt_of_le_of_lt (e 0).property.1 (he (by change (0:ℝ) < 1/2; norm_num))
    have hEm1 : (e m : ℝ) < 1/4 := hEm
    have hpm : p m = 0 := by change tent (1/2) = 0; norm_num [tent]
    have hqm : q (e m) = 0 := (hpq m).symm.trans hpm
    change tent (1 - (e m : ℝ)) = 0 at hqm
    rw [tent₄ (by linarith) (by linarith)] at hqm
    linarith
