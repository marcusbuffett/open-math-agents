import OMAStatements.S_mo_418590

open Topology OMA.S_mo_418590

theorem OMA.solution : type_of% @OMA.S_mo_418590.main := by
  have hind : IndiscreteTopology Objects := ⟨rfl⟩
  have hsep : ∀ x y : Objects, Inseparable x y :=
    TopologicalSpace.indiscrete_iff_forall_inseparable.mp hind
  have hpar : Continuous parity := continuous_induced_dom
  refine ⟨hsep, continuous_of_indiscreteTopology, continuous_of_indiscreteTopology,
    ?_, ?_, ?_, ?_⟩
  · apply continuous_induced_rng.mpr
    have h : parity ∘ identities = fun _ => false := by
      funext x
      simp [parity, identities]
    rw [h]
    exact continuous_const
  · apply continuous_induced_rng.mpr
    have h : parity ∘ inversion = parity := by
      funext a
      exact Bool.xor_comm _ _
    rwa [h]
  · apply continuous_induced_rng.mpr
    have h : parity ∘ multiplication =
        fun p : Composable => Bool.xor (parity p.val.1) (parity p.val.2) := by
      funext p
      have hc := congrArg ULift.down p.property
      simp only [Function.comp_apply, multiplication, parity]
      rw [← hc]
      cases p.val.1.source.down <;> cases p.val.1.target.down <;>
        cases p.val.2.target.down <;> rfl
    rw [h]
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => Bool.xor p.1 p.2)).comp
      ((hpar.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (hpar.comp (continuous_snd.comp continuous_subtype_val)))
  · rintro ⟨r, η, hη, hends⟩
    have h := (hsep ⟨false⟩ ⟨true⟩).map (hpar.comp hη)
    have heq := h.eq
    simp only [Function.comp_apply, parity, (hends ⟨false⟩).1, (hends ⟨true⟩).1,
      (hends ⟨false⟩).2, (hends ⟨true⟩).2] at heq
    cases hr : r.down <;> simp [hr] at heq
