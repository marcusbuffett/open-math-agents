import OMAStatements.S_mo_456886

open OMA.S_mo_456886
open Polynomial

set_option maxHeartbeats 600000 in

private theorem square_shift_bound {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (d : ZMod p) (hd : d ≠ 0) :
    Nat.card {x : ZMod p // ∃ y : ZMod p, y ^ 2 - x ^ 2 = d} ≤ (p + 1) / 2 := by
  classical
  let T := {x : ZMod p // ∃ y : ZMod p, y ^ 2 - x ^ 2 = d}
  let y (x : T) := x.2.choose
  have hy (x : T) : y x ^ 2 - x.1 ^ 2 = d := x.2.choose_spec
  let B := {x : T // y x = 0}
  let G := {x : T // y x ≠ 0}
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := by exact (ZMod.natCast_eq_zero_iff 2 p).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exact (Fact.out : p.Prime).ne_one h
    · exact hp h
  have hB : Fintype.card B ≤ 2 := by
    let P : (ZMod p)[X] := Polynomial.X ^ 2 - Polynomial.C (-d)
    have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide) _
    have hroot (x : B) : (x.1 : ZMod p) ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      have hx := hy x.1
      rw [x.2] at hx
      simp [P] at ⊢
      linear_combination -hx
    have hcard := Fintype.card_le_of_injective
      (fun x : B => (⟨(x.1 : ZMod p), hroot x⟩ : P.roots.toFinset))
      (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun t => t.val) h)))
    have hdeg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
    exact hcard.trans (by
      rw [Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans (hdeg ▸ P.card_roots'))
  let fromPair (x z : ZMod p) (hz : z ^ 2 - x ^ 2 = d) : {u : ZMod p // u ≠ 0} :=
    ⟨z - x, fun h => hd (by rw [sub_eq_zero.mp h] at hz; simpa using hz.symm)⟩
  have pair_inj {x z x' z' : ZMod p}
      (hx : z ^ 2 - x ^ 2 = d) (hx' : z' ^ 2 - x' ^ 2 = d)
      (he : z - x = z' - x') : x = x' ∧ z = z' := by
    have hprod : (z - x) * (z + x) = (z - x) * (z' + x') := by
      rw [mul_comm (z - x), ← sq_sub_sq, he, mul_comm (z' - x'), ← sq_sub_sq, hx, hx']
    have hadd : z + x = z' + x' :=
      mul_left_cancel₀ (fromPair x z hx).2 hprod
    constructor
    · apply mul_left_cancel₀ htwo
      linear_combination hadd - he
    · apply mul_left_cancel₀ htwo
      linear_combination hadd + he
  let g (x : G) (b : Bool) := if b then y x.1 else -y x.1
  have hg (x : G) (b : Bool) : g x b ^ 2 - (x.1 : ZMod p) ^ 2 = d := by
    cases b <;> simpa [g] using hy x.1
  let inject : (G × Bool) ⊕ B → {u : ZMod p // u ≠ 0} :=
    Sum.elim (fun (x,b) => fromPair x.1 (g x b) (hg x b))
      (fun x => fromPair x.1 (y x.1) (hy x.1))
  have hnonzero (x : G) (b : Bool) : g x b ≠ 0 := by
    cases b <;> simpa [g] using x.2
  have hinj : Function.Injective inject := by
    intro a b hab
    have hv := congrArg Subtype.val hab
    rcases a with ⟨a, i⟩ | a <;> rcases b with ⟨b, j⟩ | b
    · have ⟨hxy, hz⟩ := pair_inj (hg a i) (hg b j) hv
      have he : a = b := Subtype.ext (Subtype.ext hxy)
      subst b
      have hij : i = j := by
        have hn : y a.1 ≠ -y a.1 := by
          intro he
          apply a.2
          apply mul_left_cancel₀ htwo
          linear_combination he
        cases i <;> cases j
        · rfl
        · exact False.elim (hn (by simpa only [g, Bool.false_eq_true, if_false, if_true] using hz.symm))
        · exact False.elim (hn (by simpa only [g, Bool.false_eq_true, if_false, if_true] using hz))
        · rfl
      subst j
      rfl
    · exact False.elim (hnonzero a i ((pair_inj (hg a i) (hy b.1) hv).2.trans b.2))
    · exact False.elim (hnonzero b j ((pair_inj (hy a.1) (hg b j) hv).2.symm.trans a.2))
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (pair_inj (hy a.1) (hy b.1) hv).1))
  have hc := Fintype.card_le_of_injective inject hinj
  have hc' : Fintype.card G * 2 + Fintype.card B ≤ p - 1 := by
    have hcard : Fintype.card {u : ZMod p // u ≠ 0} = p - 1 := by
      rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq]
    simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hcard] using hc
  have hadd : Fintype.card G + Fintype.card B = Fintype.card T := by
    have he := Fintype.card_congr (Equiv.sumCompl (fun x : T => y x = 0))
    rw [Fintype.card_sum] at he
    exact (add_comm _ _).trans he
  change Nat.card T ≤ _
  rw [Nat.card_eq_fintype_card]
  omega

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_456886.main := by
  intro p n _ hp C
  classical
  let recover (z : Fin n → ZMod p) : ZMod p :=
    if h : ∃! a, ∀ i, ∃ y : ZMod p, a + C i * y ^ 2 = z i then h.exists.choose else 0
  refine ⟨recover, fun m => ⟨?_, ?_⟩⟩
  · intro x hx
    have hm : compatible C x m m := fun i => ⟨x i, rfl⟩
    have h : ∃! a, compatible C x m a := ⟨m, hm, hx⟩
    change (if h : ∃! a, compatible C x m a then h.exists.choose else 0) = m
    rw [dif_pos h]
    exact hx _ h.exists.choose_spec
  let A := {a : ZMod p // a ≠ m}
  let OK (a : A) (i : Fin n) :=
    {x : ZMod p // ∃ y : ZMod p, a.1 + C i * y ^ 2 = m + C i * x ^ 2}
  let Bad := {x : Fin n → ZMod p // ∃ a, a ≠ m ∧ compatible C x m a}
  let into (x : Bad) : Σ a : A, ∀ i, OK a i :=
    ⟨⟨x.2.choose, x.2.choose_spec.1⟩,
      fun i => ⟨x.1 i, x.2.choose_spec.2 i⟩⟩
  have hinj : Function.Injective into := by
    let take (t : Σ a : A, ∀ i, OK a i) : Fin n → ZMod p := fun i => (t.2 i).1
    intro x y h
    exact Subtype.ext (congrArg take h)
  have hOK (a : A) (i : Fin n) : Fintype.card (OK a i) ≤ (p + 1) / 2 := by
    by_cases hC : C i = 0
    · have : IsEmpty (OK a i) := ⟨fun x => a.2 (by simpa [hC] using x.2.choose_spec)⟩
      simp
    · let d := (m - a.1) / C i
      have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm a.2)) hC
      have hcompat (x : OK a i) : ∃ y : ZMod p, y ^ 2 - x.1 ^ 2 = d := by
        refine ⟨x.2.choose, (eq_div_iff hC).2 ?_⟩
        linear_combination x.2.choose_spec
      let cast (x : OK a i) : {x : ZMod p // ∃ y : ZMod p, y ^ 2 - x ^ 2 = d} :=
        ⟨x.1, hcompat x⟩
      exact (Fintype.card_le_of_injective cast
        (fun _ _ h => Subtype.ext (congrArg (fun t => t.val) h))).trans
        (by simpa [Nat.card_eq_fintype_card] using square_shift_bound hp d hd)
  change Nat.card Bad ≤ _
  rw [Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective into hinj).trans ?_
  rw [Fintype.card_sigma]
  have hA : Fintype.card A = p - 1 := by
    change Fintype.card {a : ZMod p // ¬ a = m} = _
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq]
  calc
    _ ≤ ∑ _a : A, ((p + 1) / 2) ^ n := by
      apply Finset.sum_le_sum
      intro a _
      rw [Fintype.card_pi]
      simpa using Finset.prod_le_prod' (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hOK a i)
    _ = _ := by simp [hA]
