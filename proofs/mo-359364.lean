import OMAStatements.S_mo_359364

open OMA.S_mo_359364
open scoped BigOperators

open CategoryTheory CategoryTheory.Abelian

theorem OMA.solution : type_of% @OMA.S_mo_359364.main := by
  intro C _ _ _ M
  constructor
  · intro S hS h₁ h₃
    constructor
    · apply subsingleton_of_forall_eq 0
      intro a
      obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₂ M hS a (h₃.1.elim _ _)
      simpa [h₁.1.elim b 0] using hb.symm
    · apply subsingleton_of_forall_eq 0
      intro a
      obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₂ hS M a (h₁.2.elim _ _)
      simpa [h₃.2.elim b 0] using hb.symm
  · intro X Y i r hir hY
    constructor
    · apply subsingleton_of_forall_eq 0
      intro a
      calc
        a = (a.comp (Ext.mk₀ i) (add_zero 1)).comp (Ext.mk₀ r) (add_zero 1) := by
          rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hir, Ext.comp_mk₀_id]
        _ = 0 := by rw [hY.1.elim (a.comp (Ext.mk₀ i) (add_zero 1)) 0, Ext.zero_comp]
    · apply subsingleton_of_forall_eq 0
      intro a
      calc
        a = (Ext.mk₀ i).comp ((Ext.mk₀ r).comp a (zero_add 1)) (zero_add 1) := by
          rw [Ext.mk₀_comp_mk₀_assoc, hir, Ext.mk₀_id_comp]
        _ = 0 := by rw [hY.2.elim ((Ext.mk₀ r).comp a (zero_add 1)) 0, Ext.comp_zero]
