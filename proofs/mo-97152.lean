import OMAStatements.S_mo_97152
import Mathlib

open Nat.Partrec (Code)
open Nat.Partrec.Code OMA.S_mo_97152

private def rejectsAt (tester c : Code) (t : ℕ) : Prop :=
  tester.evaln t (Encodable.encode c) = some 0

private instance (tester c : Code) (t : ℕ) : Decidable (rejectsAt tester c t) :=
  inferInstanceAs (Decidable (_ = _))

private theorem searchBound (tester : Code) (p : Code × ℕ) :
    ∃ t, p.2.unpair.2 < t ∨ rejectsAt tester p.1 t :=
  ⟨p.2.unpair.2 + 1, Or.inl (Nat.lt_succ_self _)⟩

private def answer (tester : Code) (p : Code × ℕ) : ℕ :=
  let t := Nat.find (searchBound tester p)
  if t ≤ p.2.unpair.2 then Nat.pair (Encodable.encode (1 : ℤ)) t
  else Nat.pair (Encodable.encode (0 : ℤ)) 0

set_option maxHeartbeats 1000000 in
private theorem answerComputable (tester : Code) : Computable (answer tester) := by
  let prec : Code × ℕ → ℕ := fun p => p.2.unpair.2
  have hprec : Primrec prec := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hrej : PrimrecPred (fun a : (Code × ℕ) × ℕ => rejectsAt tester a.1.1 a.2) :=
    Primrec.eq.comp
      (primrec_evaln.comp
        ((Primrec.snd.pair (Primrec.const tester)).pair
          (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.const (some 0))
  have hsearch := (Primrec.nat_lt.comp (hprec.comp Primrec.fst) Primrec.snd).or hrej
  have ht := Computable.find (computablePred_iff_computable_decide.mpr hsearch.decide.to_comp) (searchBound tester)
  unfold answer
  refine (Computable.cond (Primrec.nat_le.decide.to_comp.comp ht hprec.to_comp)
    (Primrec₂.natPair.to_comp.comp (Computable.const (Encodable.encode (1 : ℤ))) ht)
    (Computable.const (Nat.pair (Encodable.encode (0 : ℤ)) 0))).of_eq ?_
  intro p
  by_cases h : Nat.find (searchBound tester p) ≤ p.2.unpair.2 <;> simp [h, prec]

theorem OMA.solution : type_of% @OMA.S_mo_97152.main := by
  rintro ⟨tester, ht⟩
  obtain ⟨c, hc⟩ := fixed_point₂ (answerComputable tester).partrec.to₂
  classical
  by_cases hreject : (0 : ℕ) ∈ tester.eval (Encodable.encode c)
  · have hex : ∃ t, rejectsAt tester c t := by
      simpa [rejectsAt] using (evaln_complete.mp hreject)
    let t₀ := Nat.find hex
    have h₀ : rejectsAt tester c t₀ := Nat.find_spec hex
    let f : ℝ → ℝ := fun _ => 1 / ((t₀ : ℝ) + 1)
    have hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x := fun _ _ => by dsimp [f]; positivity
    have hrep : Represents c f := by
      intro x k _
      let p := (c, Nat.pair (Encodable.encode x) k)
      have hp : p.2.unpair.2 = k := by simp [p]
      refine ⟨answer tester p, ?_, ?_⟩
      · rw [hc]
        simp [p]
      · simp only [answer]
        split_ifs with he
        · have hl : t₀ ≤ Nat.find (searchBound tester p) := by
            apply Nat.find_min' hex
            exact (Nat.find_spec (searchBound tester p)).resolve_left (Nat.not_lt_of_ge he)
          have hu : Nat.find (searchBound tester p) ≤ t₀ :=
            Nat.find_min' (searchBound tester p) (Or.inr h₀)
          rw [le_antisymm hu hl]
          simp only [rationalValue, Nat.unpair_pair, Denumerable.ofNat_encode,
            Int.cast_one, f, sub_self, abs_zero]
          positivity
        · have hlt : k < t₀ :=
            (by simpa only [hp] using Nat.lt_of_not_ge he :
              k < Nat.find (searchBound tester p)).trans_le
              (Nat.find_min' (searchBound tester p) (Or.inr h₀))
          simp only [rationalValue, Nat.unpair_pair, Denumerable.ofNat_encode,
            Int.cast_zero, zero_div, zero_sub, abs_neg, f]
          rw [abs_of_pos (by positivity)]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hlt.le)
    rcases ht c f continuous_const.continuousOn hrep with ⟨haccept, _⟩ | ⟨_, hn⟩
    · exact (by decide : (0 : ℕ) ≠ 1) (Part.mem_unique hreject haccept)
    · exact hn hf
  · have hnever (t : ℕ) : ¬ rejectsAt tester c t :=
      fun h => hreject (evaln_sound (by simpa [rejectsAt] using h))
    have hrep : Represents c (fun _ => 0) := by
      intro x k _
      let p := (c, Nat.pair (Encodable.encode x) k)
      have hp : p.2.unpair.2 = k := by simp [p]
      refine ⟨answer tester p, ?_, ?_⟩
      · rw [hc]
        simp [p]
      · have he : ¬ Nat.find (searchBound tester p) ≤ p.2.unpair.2 :=
          Nat.not_le_of_lt ((Nat.find_spec (searchBound tester p)).resolve_right (hnever _))
        simp only [answer, if_neg he, rationalValue, Nat.unpair_pair,
          Denumerable.ofNat_encode, Int.cast_zero, zero_div, sub_zero, abs_zero]
        positivity
    rcases ht c (fun _ => 0) continuous_const.continuousOn hrep with ⟨_, ha⟩ | ⟨hr, _⟩
    · exact (lt_irrefl (0 : ℝ)) (ha 0 (by simp))
    · exact hreject hr
