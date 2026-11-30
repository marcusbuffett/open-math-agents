import OMAStatements.S_mo_435681
import Mathlib

open OMA.S_mo_435681

theorem OMA.solution : type_of% @OMA.S_mo_435681.main := by
  intro G _ H r hr hr₁ c f
  let o : G ⧸ H := ((1 : G) : G ⧸ H)
  have hbase (g : G) : g • o = (g : G ⧸ H) := by
    rw [show o = ((1 : G) : G ⧸ H) from rfl]
    rw [MulAction.Quotient.smul_mk]
    change ((g * 1 : G) : G ⧸ H) = _
    simp
  have hfix (h : H) : (h : G) • o = o := by
    rw [hbase]
    exact (QuotientGroup.eq.mpr (by simpa using h.property)).symm
  refine ⟨?_, ?_, ?_⟩
  · intro g h x
    have hm : factor r hr (g * h) x = factor r hr g (h • x) * factor r hr h x := by
      apply Subtype.ext
      simp only [factor, Subgroup.coe_mul, mul_smul]
      group
    change Multiplicative.toAdd (c (factor r hr (g * h) x)) = _
    rw [hm, map_mul]
    rfl
  · intro h
    have hm : factor r hr h o = h := by
      apply Subtype.ext
      simp [factor, hfix h, show r o = 1 from hr₁]
    change Multiplicative.toAdd (c (factor r hr h o)) = _
    rw [hm]
  · intro F hF hFc
    refine ⟨fun x ↦ F (r x) o, ?_⟩
    intro g x
    let k := factor r hr g x
    have hk : g * r x = r (g • x) * (k : G) := by
      simp [k, factor]
    have h₁ := hF g (r x) o
    rw [hbase, hr] at h₁
    have h₂ := hF (r (g • x)) (k : G) o
    rw [hfix, hFc, ← hk] at h₂
    change F g x = Multiplicative.toAdd (c k) + F (r (g • x)) o - F (r x) o
    omega
