import OMAStatements.S_mo_441060

open OMA.S_mo_441060
open scoped BigOperators

open Set

theorem OMA.solution : type_of% @OMA.S_mo_441060.main := by
  intro X _ R
  let q := Quotient.mk R
  have hq : Topology.IsQuotientMap q := isQuotientMap_quotient_mk'
  have hhit (S : Set X) : hit R S = q ⁻¹' (q '' S) := by
    ext x
    exact ⟨fun ⟨u, hu, hxu⟩ => ⟨u, hu, Quotient.sound (R.symm hxu)⟩,
      fun ⟨u, hu, hux⟩ => ⟨u, hu, R.symm (Quotient.exact hux)⟩⟩
  have hopen : (∀ U : Set X, IsOpen U → IsOpen (hit R U)) ↔ IsOpenMap q := by
    constructor
    · intro h U hU
      exact hq.isOpen_preimage.mp (hhit U ▸ h U hU)
    · intro h U hU
      rw [hhit]
      exact (h U hU).preimage hq.continuous
  have hclosed : (∀ C : Set X, IsClosed C → IsClosed (hit R C)) ↔ IsClosedMap q := by
    constructor
    · intro h C hC
      exact hq.isClosed_preimage.mp (hhit C ▸ h C hC)
    · intro h C hC
      rw [hhit]
      exact (h C hC).preimage hq.continuous
  refine ⟨hopen, hclosed, fun [_] h => ⟨fun y => ?_⟩⟩
  obtain ⟨x, rfl⟩ := hq.surjective y
  simpa only [Set.image_singleton] using hclosed.mp h {x} isClosed_singleton
