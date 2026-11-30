import OMAStatements.S_mo_229106
import Mathlib

open OMA.S_mo_229106
open scoped BigOperators

private def signed (b : Bool) (a : ℕ) : ℤ :=
  if b then (a : ℤ) + 1 else -((a : ℤ) + 1)

private lemma abs_signed (b : Bool) (a : ℕ) : (signed b a).natAbs = a + 1 := by
  have h : ((a : ℤ) + 1).natAbs = a + 1 := by omega
  cases b
  · change (-((a : ℤ) + 1)).natAbs = _
    exact (Int.natAbs_neg _).trans h
  · exact h

private lemma sign_signed (b : Bool) (a : ℕ) : (0 < signed b a) ↔ b = true := by
  cases b <;> simp [signed]

private lemma signed_abs {z : ℤ} (hz : z ≠ 0) :
    signed (decide (0 < z)) (z.natAbs - 1) = z := by
  unfold signed
  by_cases h : 0 < z
  · simp [h]
    omega
  · simp [h]
    omega

private noncomputable def vector {r d : ℕ} (c : Codes r d) (i : Fin d) : ℤ := by
  classical
  exact if h : i ∈ c.1.val then signed (c.2.1 ⟨i, h⟩) (c.2.2.val.count (some ⟨i, h⟩)) else 0

private lemma vector_abs_sum {r d : ℕ} (c : Codes r d) :
    ∑ i, (vector c i).natAbs = c.1.val.card + ∑ i : c.1.val, c.2.2.val.count (some i) := by
  classical
  calc
    _ = ∑ i ∈ c.1.val, (vector c i).natAbs := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ hi
      simp [vector, hi]
    _ = ∑ i : c.1.val, (vector c i.val).natAbs :=
      (Finset.sum_coe_sort _ _).symm
    _ = ∑ i : c.1.val, (c.2.2.val.count (some i) + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [vector, dif_pos i.property, abs_signed]
    _ = _ := by simp [Finset.sum_add_distrib, add_comm]

private lemma counts {A : Type} [Fintype A] [DecidableEq A] {k : ℕ} (t : Sym (Option A) k) :
    t.val.count none + (∑ i : A, t.val.count (some i)) = k := by
  rw [← Fintype.sum_option (fun i ↦ t.val.count i)]
  rw [Multiset.sum_count_eq_card (fun _ _ ↦ Finset.mem_univ _), t.property]

private noncomputable def decode {r d : ℕ} (c : Codes r d) : Ball r d := by
  classical
  refine ⟨vector c, ?_⟩
  have hc := counts c.2.2
  have hs := c.1.property
  rw [vector_abs_sum]
  omega

private lemma support_decode {r d : ℕ} (c : Codes r d) (i : Fin d) :
    vector c i ≠ 0 ↔ i ∈ c.1.val := by
  classical
  by_cases hi : i ∈ c.1.val
  · simp only [vector, hi, ↓reduceDIte, iff_true]
    intro h
    have h' := congrArg Int.natAbs h
    simp [abs_signed] at h'
  · simp [vector, hi]

theorem OMA.solution : type_of% @OMA.S_mo_229106.main := by
  classical
  intro r d
  constructor
  · apply Nonempty.intro
    apply Equiv.ofBijective decode
    constructor
    · intro ⟨s, sg, m⟩ ⟨t, tg, n⟩ h
      have he (i : Fin d) : vector ⟨s, sg, m⟩ i = vector ⟨t, tg, n⟩ i :=
        congrArg (fun a : Ball r d ↦ a.val i) h
      have hs : s = t := Subtype.ext (Finset.ext fun i ↦ by
        rw [← support_decode (c := ⟨s, sg, m⟩), ← support_decode (c := ⟨t, tg, n⟩), he])
      subst t
      have hx (i : s.val) : signed (sg i) (m.val.count (some i)) =
          signed (tg i) (n.val.count (some i)) := by
        simpa only [vector, dif_pos i.property] using he i.val
      have hsign : sg = tg := by
        funext i
        have hpos := congrArg (fun z : ℤ ↦ 0 < z) (hx i)
        change (0 < signed (sg i) _) = (0 < signed (tg i) _) at hpos
        rw [propext (sign_signed _ _), propext (sign_signed _ _)] at hpos
        cases hi : sg i <;> cases hj : tg i <;> simp_all
      have hmag (i : s.val) : m.val.count (some i) = n.val.count (some i) := by
        have hm := congrArg Int.natAbs (hx i)
        simpa [abs_signed] using hm
      have hmult : m = n := by
        apply Subtype.ext
        apply Multiset.ext.mpr
        intro a
        cases a with
        | some i => exact hmag i
        | none =>
          have hm := counts m
          have hn := counts n
          simp only [hmag] at hm
          omega
      rw [hsign, hmult]
    · intro x
      let s := Finset.univ.filter fun i : Fin d ↦ x.val i ≠ 0
      have hs (i : Fin d) : i ∈ s ↔ x.val i ≠ 0 := by simp [s]
      have hh : (∑ i : s, (x.val i.val).natAbs) = ∑ i, (x.val i).natAbs := by
        rw [Finset.sum_coe_sort s (fun i ↦ (x.val i).natAbs)]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hz : x.val i = 0 := not_ne_iff.mp (fun h ↦ hi ((hs i).mpr h))
        simp [hz]
      have hpos (i : s) : 0 < (x.val i.val).natAbs := by
        simpa using (hs i.val).mp i.property
      let a (i : s) := (x.val i.val).natAbs - 1
      have ha : s.card + (∑ i, a i) = ∑ i, (x.val i).natAbs := by
        rw [← hh]
        simp only [← Fintype.card_coe, Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [a]
        have := hpos i
        omega
      have hle : s.card ≤ r := by have := x.property; omega
      let b : Option s → ℕ := fun i ↦ i.elim (r - s.card - ∑ i, a i) a
      let u : Option s →₀ ℕ := Finsupp.equivFunOnFinite.symm b
      let m := u.toMultiset
      have hc : m.card = r - s.card := by
        rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (by simp)]
        change (∑ i, b i) = _
        rw [Fintype.sum_option b]
        change r - s.card - (∑ i, a i) + (∑ i, a i) = _
        have := x.property
        omega
      let c : Codes r d := ⟨⟨s, hle⟩, fun i ↦ decide (0 < x.val i.val), ⟨m, hc⟩⟩
      refine ⟨c, Subtype.ext (funext fun i ↦ ?_)⟩
      change vector c i = x.val i
      by_cases hi : i ∈ s
      · simp only [vector, c, dif_pos hi]
        have hcount : m.count (some (⟨i, hi⟩ : s)) = a ⟨i, hi⟩ := by
          rw [← Multiset.toFinsupp_apply, Finsupp.toMultiset_toFinsupp]
          rfl
        rw [hcount]
        exact signed_abs ((hs i).mp hi)
      · have h := not_ne_iff.mp (fun hn ↦ hi ((hs i).mpr hn))
        simp [vector, c, hi, h]
  · intro s hs
    rw [Nat.card_eq_fintype_card]
    unfold DataFor
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_coe]
    congr 1
    rw [show s.card + 1 + (r - s.card) - 1 = r by omega]
    exact Nat.choose_symm hs
