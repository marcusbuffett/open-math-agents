import OMAStatements.S_mo_313581
import Mathlib

open Filter CategoryTheory Opposite TopCat TopologicalSpace Set OMA.S_mo_313581
open scoped nonZeroDivisors

private theorem isOpen_unit_locus {X : TopCat} (F : X.Presheaf CommRingCat)
    (s : F.obj (op ⊤)) : IsOpen {x | IsUnit (F.Γgerm x s)} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp hx
  obtain ⟨U, hxU, u, hu⟩ := F.exists_germ_eq t
  let i : U ⟶ (⊤ : Opens X) := homOfLE le_top
  have hmul : F.germ U x hxU (F.map i.op s * u) = F.germ U x hxU 1 := by
    change (F.germ U x hxU).hom (F.map i.op s * u) = (F.germ U x hxU).hom 1
    rw [map_mul, map_one]
    change F.germ U x hxU (F.map i.op s) * F.germ U x hxU u = 1
    rw [F.Γgerm_res_apply x hxU s, hu]
    exact ht
  obtain ⟨W, hxW, j, k, heq⟩ := F.germ_eq x hxU hxU _ _ hmul
  refine mem_of_superset (W.isOpen.mem_nhds hxW) ?_
  intro y hy
  change IsUnit (F.Γgerm y s)
  refine isUnit_iff_exists_inv.mpr ⟨F.germ W y hy (F.map j.op u), ?_⟩
  have he : F.map (j ≫ i).op s * F.map j.op u = 1 := by
    change F.map (j ≫ i).op s * (F.map j.op).hom u = 1
    rw [op_comp, F.map_comp, ConcreteCategory.comp_apply]
    change (F.map j.op).hom (F.map i.op s) * (F.map j.op).hom u = 1
    rw [← map_mul]
    simpa only [map_one] using heq
  have hm := congrArg (F.germ W y hy).hom he
  rw [map_mul, map_one] at hm
  change F.germ W y hy (F.map (j ≫ i).op s) * F.germ W y hy (F.map j.op u) = 1 at hm
  rwa [F.Γgerm_res_apply y hy s] at hm

private theorem unit_two (x : ℝ) :
    IsUnit (algebraMap ℤ (Localization (S x)) (2 : ℤ)) ↔ x = 0 := by
  classical
  by_cases hx : x = 0
  · subst x
    have hh : (2 : ℤ) ∈ S 0 := by simp [S, mem_nonZeroDivisors_iff_ne_zero]
    exact iff_of_true (IsLocalization.map_units _ ⟨2, hh⟩) rfl
  · simp only [hx, iff_false]
    intro h
    let e := IsLocalization.atUnits ℤ (S x)
      (S := Localization (S x)) (by simp [S, hx])
    have he : e 2 = algebraMap ℤ (Localization (S x)) 2 := e.commutes 2
    rw [← he] at h
    have h' := h.map e.symm.toRingHom
    change IsUnit (e.symm (e (2 : ℤ))) at h'
    rw [e.symm_apply_apply] at h'
    norm_num [Int.isUnit_iff] at h'

theorem OMA.solution : type_of% @OMA.S_mo_313581.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro x a ha
    have hS : S x ≤ ℤ⁰ := by unfold S; split <;> simp
    have hz : a = 0 := (IsLocalization.injective (Localization (S x)) hS) (by simpa using ha)
    exact ⟨univ, isClopen_univ, mem_univ _, fun _ _ ↦ by simp [hz]⟩
  · rintro ⟨F, r, e, he⟩
    have hu := isOpen_unit_locus F.presheaf (r 2)
    have heq : {x : ℝ | IsUnit (F.presheaf.Γgerm x (r 2))} = {0} := by
      ext x
      change IsUnit (F.presheaf.Γgerm x (r 2)) ↔ x = 0
      rw [← unit_two x, ← he x]
      exact ⟨fun h ↦ h.map (e x).toRingHom, fun h ↦ by simpa using h.map (e x).symm.toRingHom⟩
    rw [heq] at hu
    exact not_isOpen_singleton (0 : ℝ) hu
