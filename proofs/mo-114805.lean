import OMAStatements.S_mo_114805
import Mathlib

open OMA.S_mo_114805

private def centered {A : Type*} [Ring A] [Algebra ℂ A] (φ : A →ₗ[ℂ] ℂ) :
    Fin 2 × A → Fin 2 × A :=
  fun p => (p.1, p.2 - φ p.2 • (1 : A))

private theorem expansion {A : Type*} [Ring A] [Algebra ℂ A] (φ : A →ₗ[ℂ] ℂ)
    (w : Word A) :
    wordProduct (w.map (centered φ)) =
      (((1, w) :: properTerms φ w).map (fun p => p.1 • wordProduct p.2)).sum := by
  induction w with
  | nil => simp [wordProduct, properTerms]
  | cons x xs ih =>
    let terms := (1, xs) :: properTerms φ xs
    let value : ℂ × Word A → A := fun p => p.1 • wordProduct p.2
    have ih' : wordProduct (xs.map (centered φ)) = (terms.map value).sum := ih
    change (x.2 - φ x.2 • 1) * wordProduct (xs.map (centered φ)) = _
    rw [ih', sub_mul, smul_mul_assoc, one_mul]
    have hkeep (p : ℂ × Word A) : value (p.1, x :: p.2) = x.2 * value p := by
      change p.1 • (x.2 * wordProduct p.2) = x.2 * (p.1 • wordProduct p.2)
      exact (mul_smul_comm _ _ _).symm
    have homit (p : ℂ × Word A) :
        value (-φ x.2 * p.1, p.2) = -(φ x.2 • value p) := by
      change (-φ x.2 * p.1) • wordProduct p.2 = -(φ x.2 • (p.1 • wordProduct p.2))
      rw [mul_smul, neg_smul]
    change x.2 * (terms.map value).sum - φ x.2 • (terms.map value).sum =
      (((terms.map (fun p => (p.1, x :: p.2))) ++
         (terms.map (fun p => (-φ x.2 * p.1, p.2)))).map value).sum
    simp only [List.map_append, List.sum_append, List.map_map]
    rw [show value ∘ (fun p => (p.1, x :: p.2)) = (fun p => x.2 * value p) from funext hkeep,
      show value ∘ (fun p => (-φ x.2 * p.1, p.2)) = (fun p => -(φ x.2 • value p)) from
        funext homit]
    rw [List.sum_map_mul_left]
    have hsum := map_list_sum (-((DistribSMul.toAddMonoidHom A (φ x.2)))) (terms.map value)
    change -(φ x.2 • (terms.map value).sum) =
      ((terms.map value).map (fun a => -(φ x.2 • a))).sum at hsum
    rw [List.map_map] at hsum
    rw [sub_eq_add_neg, hsum]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_114805.main := by
  intro A _ _ φ S hunit hfree
  refine ⟨?_, ?_, ?_⟩
  · intro w hne hchain hw
    have hcenter : φ (wordProduct (w.map (centered φ))) = 0 := by
      apply hfree (w.map (centered φ))
      · simpa
      · simpa [List.isChain_map, centered] using hchain
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact ⟨(S q.1).sub_mem (hw q hq) ((S q.1).smul_mem (S q.1).one_mem _),
          by simp [centered, hunit]⟩
    rw [expansion, map_list_sum, List.map_map, List.map_cons, List.sum_cons] at hcenter
    simp only [Function.comp_apply, map_smul, smul_eq_mul, one_mul] at hcenter
    rw [show (⇑φ ∘ fun p : ℂ × Word A => p.1 • wordProduct p.2) =
      (fun p => p.1 * φ (wordProduct p.2)) by
        funext p
        simp] at hcenter
    exact eq_neg_of_add_eq_zero_left hcenter
  · intro w
    induction w with
    | nil => simp [properTerms]
    | cons x xs ih =>
      intro p hp
      simp only [properTerms, List.mem_append, List.mem_map, List.mem_cons] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq | hq, rfl⟩
      · exact Nat.succ_lt_succ (ih q hq)
      · subst q
        exact Nat.lt_succ_self _
      · exact (ih q hq).trans (Nat.lt_succ_self _)
  · intro u v i x y
    simp [wordProduct, List.prod_append, mul_assoc]
