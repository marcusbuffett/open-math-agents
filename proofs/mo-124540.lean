import OMAStatements.S_mo_124540

open OMA.S_mo_124540 LinearMap
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_124540.main := by
  intro K P E _ _ _ _ V _ _ s t f W _ _
  classical
  constructor
  · intro a
    constructor
    · intro ha
      let u : W →ₗ[K] (constraints s t f).ker :=
        (LinearMap.pi a).codRestrict _ fun x => by
          apply LinearMap.mem_ker.mpr
          funext e
          have h := LinearMap.congr_fun (ha e) x
          exact sub_eq_zero.mpr h
      refine ⟨u, fun _ => rfl, ?_⟩
      intro w hw
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext v
      exact LinearMap.congr_fun (hw v) x
    · rintro ⟨u, hu, _⟩ e
      apply LinearMap.ext
      intro x
      have h := congrFun ((u x).property : constraints s t f (u x).val = 0) e
      change f e ((u x).val (s e)) - (u x).val (t e) = 0 at h
      have hs : (u x).val (s e) = a (s e) x := LinearMap.congr_fun (hu (s e)) x
      have ht : (u x).val (t e) = a (t e) x := LinearMap.congr_fun (hu (t e)) x
      simpa only [hs, ht, comp_apply] using sub_eq_zero.mp h
  · intro b
    let d : ((v : P) → V v) →ₗ[K] W := ∑ v, b v ∘ₗ proj v
    have hd (v : P) : d ∘ₗ single K V v = b v := by
      apply LinearMap.ext
      intro x
      simp only [d, comp_apply, single_apply, LinearMap.sum_apply, proj_apply]
      rw [Finset.sum_eq_single v]
      · rw [Pi.single_eq_same]
      · intro w _ h
        rw [Pi.single_eq_of_ne h, map_zero]
      · simp
    have hrel (e : E) :
        relations s t f ∘ₗ single K (fun e => V (s e)) e =
          single K V (s e) - single K V (t e) ∘ₗ f e := by
      apply LinearMap.ext
      intro x
      simp only [relations, comp_apply, single_apply, LinearMap.sum_apply, proj_apply, LinearMap.sub_apply]
      rw [Finset.sum_eq_single e]
      · rw [Pi.single_eq_same]
      · intro a _ h
        simp [Pi.single_eq_of_ne h]
      · simp
    constructor
    · intro hb
      have hkill : d ∘ₗ relations s t f = 0 := by
        apply LinearMap.pi_ext'
        intro e
        rw [comp_assoc, hrel, comp_sub, ← comp_assoc, hd, hd, hb, sub_self, zero_comp]
      let u := (relations s t f).range.liftQ d (range_le_ker_iff.mpr hkill)
      refine ⟨u, ?_, ?_⟩
      · intro v
        rw [← comp_assoc, Submodule.liftQ_mkQ, hd]
      · intro w hw
        apply LinearMap.ext
        intro y
        obtain ⟨x, rfl⟩ := (relations s t f).range.mkQ_surjective y
        have he : w ∘ₗ (relations s t f).range.mkQ = d := by
          apply LinearMap.pi_ext'
          intro v
          rw [comp_assoc, hw, hd]
        exact LinearMap.congr_fun he x
    · rintro ⟨u, hu, _⟩ e
      let q := (relations s t f).range.mkQ
      have hq : q ∘ₗ relations s t f = 0 :=
        range_le_ker_iff.mp (by simp [q, Submodule.ker_mkQ])
      have hcancel : (u ∘ₗ q) ∘ₗ (relations s t f ∘ₗ single K _ e) = 0 := by
        rw [← comp_assoc, comp_assoc _ q u, hq, comp_zero, zero_comp]
      have hsrc : (u ∘ₗ q) ∘ₗ single K V (s e) = b (s e) := by
        rw [comp_assoc]
        exact hu (s e)
      have htgt : (u ∘ₗ q) ∘ₗ single K V (t e) = b (t e) := by
        rw [comp_assoc]
        exact hu (t e)
      rw [hrel, comp_sub, ← comp_assoc (f e) (single K V (t e)) (u ∘ₗ q), hsrc, htgt] at hcancel
      exact (sub_eq_zero.mp hcancel).symm
