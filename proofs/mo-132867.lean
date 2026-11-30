import OMAStatements.S_mo_132867

open OMA.S_mo_132867
open scoped BigOperators

open MvPolynomial Set

private theorem unit_ideal_iff_no_points {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (I : Ideal (MvPolynomial (Option (Fin n)) K)) : I = ⊤ ↔ zeroLocus K I = ∅ := by
  constructor
  · rintro rfl
    exact zeroLocus_top
  · intro h
    have hr := vanishingIdeal_zeroLocus_eq_radical (K := K) I
    rw [h, vanishingIdeal_empty] at hr
    have h1 : (1 : MvPolynomial (Option (Fin n)) K) ∈ I.radical := hr ▸ Submodule.mem_top
    obtain ⟨N, hN⟩ := Ideal.mem_radical_iff.mp h1
    exact Ideal.eq_top_of_isUnit_mem _ (by simpa using hN) isUnit_one

private theorem redundancy {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔
      redundancyIdeal S p = ⊤ := by
  rw [unit_ideal_iff_no_points, redundancyIdeal, zeroLocus_span, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h z hz
    have hp : eval (z ∘ some) p = 0 := h (z ∘ some) (fun f hf => by
      simpa [eval_rename] using hz (rename some f) (Or.inl ⟨f, hf, rfl⟩))
    have ht := hz (1 - X none * rename some p) (Or.inr rfl)
    simp [eval_rename, hp] at ht
  · intro h x hx
    by_contra hp
    let z : Option (Fin n) → K := fun i => i.elim (eval x p)⁻¹ x
    apply h z
    intro f hf
    rcases hf with ⟨g, hg, rfl⟩ | h'
    · simpa [eval_rename, z, Function.comp_def] using hx g hg
    · rw [Set.mem_singleton_iff] at h'
      subst f
      simp [eval_rename, z, Function.comp_def, hp]

theorem OMA.solution : type_of% @OMA.S_mo_132867.main := by
  refine ⟨@redundancy, ?_, ?_⟩
  · intro K _ _ n S T
    simp only [← redundancy, zeroLocus_span]
    change ({x : Fin n → K | ∀ f ∈ T, eval x f = 0} =
      {x : Fin n → K | ∀ f ∈ S, eval x f = 0}) ↔ _
    constructor
    · intro h
      constructor
      · intro p hp x hx
        have hmem : x ∈ {x : Fin n → K | ∀ f ∈ T, eval x f = 0} := hx
        rw [h] at hmem
        exact hmem p hp
      · intro p hp x hx
        have hmem : x ∈ {x : Fin n → K | ∀ f ∈ S, eval x f = 0} := hx
        rw [← h] at hmem
        exact hmem p hp
    · intro ⟨hS, hT⟩
      ext x
      exact ⟨fun hx p hp => hS p hp x hx, fun hx p hp => hT p hp x hx⟩
  · intro h
    have hbad := h 1 0 0 (by norm_num)
    norm_num at hbad
