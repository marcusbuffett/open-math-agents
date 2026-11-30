import OMAStatements.S_mo_432486

open OMA.S_mo_432486
open scoped BigOperators

open Term

private def firstVar : Term → ℕ
  | var i => i
  | pow a _ => firstVar a
  | _ => 0

private theorem eval_projection {α : Type} (op : Operations α)
    (hp : ∀ a b, op.pow a b = a) (v : ℕ → α) {t : Term} (ht : ExpOnly t) :
    evaluate op v t = v (firstVar t) := by
  induction ht with
  | var => rfl
  | pow ha hb iha ihb => simp only [evaluate, hp, firstVar, iha]

private theorem nat_eval_pos (v : ℕ → ℕ) (hv : ∀ i, 0 < v i) {t : Term}
    (ht : ExpOnly t) : 0 < evaluate naturalOperations v t := by
  induction ht with
  | var i => exact hv i
  | pow _ _ ih _ => exact Nat.pow_pos ih

private theorem nat_eval_one (v : ℕ → ℕ) (hv : ∀ i, 0 < v i) {t : Term}
    (ht : ExpOnly t) : evaluate naturalOperations v t = 1 ↔ v (firstVar t) = 1 := by
  induction ht with
  | var => rfl
  | @pow a b ha hb iha ihb =>
    change evaluate naturalOperations v a ^ evaluate naturalOperations v b = 1 ↔ _
    have hp := nat_eval_pos v hv hb
    rw [pow_eq_one_iff_of_nonneg (Nat.zero_le _) hp.ne']
    exact iha

private theorem projection_is_model {α : Type} (op : Operations α)
    (hp : ∀ a b, op.pow a b = a) : ExpModel op := by
  intro s t hs ht he v
  rw [eval_projection op hp v hs, eval_projection op hp v ht]
  congr 1
  by_contra hne
  let w : ℕ → ℕ := fun i => if i = firstVar s then 1 else 2
  have hw : ∀ i, 0 < w i := by
    intro i
    by_cases hi : i = firstVar s <;> simp [w, hi]
  have h₁ := (nat_eval_one w hw hs).2 (by simp [w])
  have h₂ := (nat_eval_one w hw ht).1 ((he w).symm.trans h₁)
  simp [w, Ne.symm hne] at h₂

private def shift : Term → Term
  | var i => var (i + 1)
  | pow a b => pow (shift a) (shift b)
  | add a b => add (shift a) (shift b)
  | mul a b => mul (shift a) (shift b)
  | neg a => neg (shift a)
  | zero => zero
  | one => one

private theorem eval_shift {α : Type} (op : Operations α) (v : ℕ → α) (t : Term) :
    evaluate op v (shift t) = evaluate op (fun i => v (i + 1)) t := by
  induction t <;> simp_all [shift, evaluate]

private theorem shift_ring {t : Term} (ht : RingOnly t) : RingOnly (shift t) := by
  induction ht with
  | var => exact RingOnly.var _
  | add _ _ ha hb => exact RingOnly.add ha hb
  | mul _ _ ha hb => exact RingOnly.mul ha hb
  | neg _ h => exact RingOnly.neg h
  | zero => exact RingOnly.zero
  | one => exact RingOnly.one

private def rules : Set (Term × Term) :=
  {e | (∃ i, e.1 = var i) ∧ RingOnly e.2 ∧ RingLaw e.1 e.2}

private theorem laws_follow (s t : Term) (hs : RingOnly s) (ht : RingOnly t) (hst : RingLaw s t) {α : Type}
    (op : Operations α) (h : ∀ e ∈ rules, Satisfies op e.1 e.2) : Satisfies op s t := by
  have hzero : ∀ a, op.add op.zero a = a := by
    intro a
    have hh := h (var 0, add zero (var 0)) ⟨⟨0, rfl⟩, .add .zero (.var 0), ?_⟩ (fun _ => a)
    · exact hh.symm
    intro R _ v
    change v 0 = 0 + v 0
    exact (zero_add _).symm
  have hneg : ∀ a, op.neg (op.neg a) = a := by
    intro a
    have hh := h (var 0, neg (neg (var 0))) ⟨⟨0, rfl⟩, .neg (.neg (.var 0)), ?_⟩ (fun _ => a)
    · exact hh.symm
    intro R _ v
    change v 0 = - -v 0
    exact (neg_neg _).symm
  have hcancel : ∀ a b, op.add (op.add a b) (op.neg b) = a := by
    intro a b
    have hh := h (var 0, add (add (var 0) (var 1)) (neg (var 1)))
      ⟨⟨0, rfl⟩, .add (.add (.var 0) (.var 1)) (.neg (.var 1)), ?_⟩
      (fun i => if i = 0 then a else b)
    · simpa [evaluate] using hh.symm
    intro R _ v
    change v 0 = (v 0 + v 1) + -v 1
    simp
  let checker := add (var 0) (add (shift s) (neg (shift t)))
  have hcheck : (var 0, checker) ∈ rules := by
    refine ⟨⟨0, rfl⟩, .add (.var 0) (.add (shift_ring hs) (.neg (shift_ring ht))), ?_⟩
    intro R _ v
    change v 0 = v 0 + (evaluate (ringOperations R) v (shift s) +
      -evaluate (ringOperations R) v (shift t))
    rw [eval_shift, eval_shift, hst R (fun i => v (i + 1)), add_neg_cancel, add_zero]
  intro v
  let w : ℕ → α := Nat.rec op.zero (fun i _ => v i)
  have hh := h (var 0, checker) hcheck w
  have hdiff : op.zero = op.add (evaluate op v s) (op.neg (evaluate op v t)) := by
    simpa [checker, evaluate, eval_shift, w, hzero] using hh
  have hc := hcancel (evaluate op v s) (op.neg (evaluate op v t))
  rw [← hdiff, hneg, hzero] at hc
  exact hc.symm

theorem OMA.solution : type_of% @OMA.S_mo_432486.main := by
  refine ⟨rules, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨⟨i, rfl⟩, _⟩
    exact ExpOnly.var _
  · intro s t hs ht
    constructor
    · intro h α op _ hE
      exact laws_follow s t hs ht h op hE
    · intro h α _
      exact h α (ringOperations α) (projection_is_model _ fun _ _ => rfl)
        (fun e he => he.2.2 α)
