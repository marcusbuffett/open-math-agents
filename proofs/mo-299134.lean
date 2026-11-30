import OMAStatements.S_mo_299134

open OMA.S_mo_299134
open scoped BigOperators

open Set

private theorem principal_mem {S : Type} [TopologicalSpace S] [DiscreteTopology S]
    (A : Set S) (s : S) : stoneCechUnit s ∈ closure (stoneCechUnit '' A) ↔ s ∈ A := by
  classical
  let f : S → Bool := fun x => if x ∈ A then true else false
  have hf : Continuous f := continuous_of_discreteTopology
  have hclosed : IsClosed (stoneCechExtend hf ⁻¹' ({true} : Set Bool)) :=
    isClosed_singleton.preimage (continuous_stoneCechExtend hf)
  have hsub : stoneCechUnit '' A ⊆ stoneCechExtend hf ⁻¹' ({true} : Set Bool) := by
    rintro _ ⟨a, ha, rfl⟩
    simp [f, ha]
  constructor
  · intro h
    have hh := closure_minimal hsub hclosed h
    simpa [f] using hh
  · intro h
    exact subset_closure ⟨s, h, rfl⟩

private def truncated (a b : Bool) : Option Bool :=
  if a && b then none else some (a || b)

theorem OMA.solution : type_of% @OMA.S_mo_299134.main := by
  constructor
  · intro h
    letI : TopologicalSpace Bool := ⊥
    letI : DiscreteTopology Bool := ⟨rfl⟩
    let op := productRelation truncated 2
    have hassoc : associative truncated := by unfold associative; decide
    have hadeq : adequate op univ := by
      intro F _
      refine ⟨fun _ => false, mem_univ _, fun x _ => ⟨x, ?_⟩⟩
      intro i
      cases x i <;> rfl
    have hcofinal : cofinalDomains op univ univ := by
      intro F hF
      exact ⟨F, hF, fun _ _ hdom => hdom⟩
    have hclosed : closedUnder op univ := fun _ _ _ _ _ _ => mem_univ _
    have hideal : twoSidedIdeal op univ univ := ⟨subset_rfl, fun _ _ _ _ _ _ => mem_univ _⟩
    let y : Fin 2 → Bool := fun _ => true
    have hy := h Bool 2 truncated hassoc univ univ hclosed hadeq hcofinal
      (fun _ => mem_univ _) hideal hadeq hcofinal
      (show stoneCechUnit y ∈ stoneCechUnit '' (univ : Set (Fin 2 → Bool)) from
        ⟨y, mem_univ _, rfl⟩)
    have hyy := (principal_mem (rightDomain op y) y).1 (hy y (mem_univ _))
    obtain ⟨z, hz⟩ := hyy
    have h0 := hz 0
    change none = some (z 0) at h0
    cases h0
  · intro S _ _ mul _ y
    change (∀ x ∈ (univ : Set S), stoneCechUnit y ∈
      closure (stoneCechUnit '' rightDomain (fun a b c => mul a b = some c) x)) ↔ _
    simp only [mem_univ, forall_const, principal_mem]
    apply forall_congr'
    intro x
    cases h : mul x y <;> simp [rightDomain, h]
