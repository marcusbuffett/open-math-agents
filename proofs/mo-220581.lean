import OMAStatements.S_mo_220581
import Mathlib

open OMA.S_mo_220581

private theorem canPair (d : ℕ) (s : Multiset (Fin 3)) (hs : s.card = 2 * d) :
    ∃ t : Multiset (Sym2 (Fin 3)), t.card = d ∧ t.bind Sym2.toMultiset = s := by
  induction d generalizing s with
  | zero =>
    have h : s = 0 := Multiset.card_eq_zero.mp (by simpa using hs)
    exact ⟨0, by simp, by simp [h]⟩
  | succ d ih =>
    have h1 : s.card = (2 * d + 1) + 1 := by omega
    obtain ⟨a, r, rfl, hr⟩ := Multiset.card_eq_succ_iff.mp h1
    obtain ⟨b, u, rfl, hu⟩ := Multiset.card_eq_succ_iff.mp hr
    obtain ⟨t, ht, htu⟩ := ih u hu
    refine ⟨s(a, b) ::ₘ t, by simp [ht], ?_⟩
    rw [Multiset.cons_bind, htu]
    simp [Sym2.toMultiset, ← Multiset.cons_coe, Multiset.cons_add]

theorem OMA.solution : type_of% @OMA.S_mo_220581.main := by
  intro d
  classical
  have h : Function.Surjective (flatten d) := by
    intro s
    obtain ⟨t, ht, hts⟩ := canPair d s.val s.property
    exact ⟨⟨t, ht⟩, Subtype.ext hts⟩
  have hs : Function.Surjective (substitute d) := Finsupp.mapDomain_surjective h
  refine ⟨hs, ?_⟩
  have hd := (substitute d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_finsupp_self,
    Module.finrank_finsupp_self, Sym.card_sym_eq_choose, Sym.card_sym_eq_choose,
    Sym2.card, Fintype.card_fin] at hd
  rw [show Nat.choose 4 2 = 6 by decide] at hd
  rw [show 3 + 2 * d - 1 = 2 * d + 2 by omega, show 6 + d - 1 = d + 5 by omega] at hd
  omega
