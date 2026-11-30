import OMAStatements.S_mo_44888
import Mathlib

open Finset OMA.S_mo_44888

theorem OMA.solution : type_of% @OMA.S_mo_44888.main := by
  classical
  intro U I _ _ _ sets k p hp
  dsimp only
  let a := row sets p
  have hdiv (i : Rows I k) (x : U × Fin (k + 1)) :
      p x ∣ a i ↔ covers sets i x = false := by
    change p x ∣ row sets p i ↔ _
    rw [row, (hp x).prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨y, hy, h⟩
      have he : y = x := p.injective (((hp y).dvd_iff_eq (hp x).ne_one).mp h)
      subst y
      exact (mem_filter.mp hy).2
    · intro hx
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, dvd_rfl⟩
  have hgcd (S : Finset (Rows I k)) :
      S.gcd a = 1 ↔ ∀ x, ∃ i ∈ S, covers sets i x = true := by
    constructor
    · intro he x
      by_contra! h
      have hd : p x ∣ S.gcd a := dvd_gcd_iff.mpr fun i hi =>
        (hdiv i x).mpr (Bool.eq_false_of_not_eq_true (h i hi))
      rw [he] at hd
      exact (hp x).ne_one (Nat.dvd_one.mp hd)
    · intro h
      by_contra hn
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hn
      obtain ⟨i, hi, _⟩ := h (Classical.choice ‹Nonempty U›, 0)
      have hdi := hqd.trans (S.gcd_dvd hi)
      change q ∣ row sets p i at hdi
      rw [row, hq.prime.dvd_finsetProd_iff] at hdi
      obtain ⟨x, _, hpx⟩ := hdi
      have he := ((hp x).dvd_iff_eq hq.ne_one).mp hpx
      obtain ⟨j, hj, hcover⟩ := h x
      have hbad := (hdiv j x).mp ((he ▸ hqd).trans (S.gcd_dvd hj))
      simp [hcover] at hbad
  refine ⟨by simp [fallback], (hgcd _).mpr ?_, ?_⟩
  · intro x
    exact ⟨.inr x.2, by simp [fallback], by simp [covers]⟩
  constructor
  · rintro ⟨S, hS, hspan⟩
    have hsmall := S.card_toRight_le.trans hS
    have hex : ∃ j : Fin (k + 1), Sum.inr j ∉ S := by
      by_contra! hn
      have he : S.toRight = univ := eq_univ_of_forall fun j => mem_toRight.mpr (hn j)
      simp [he] at hsmall
    obtain ⟨j, hj⟩ := hex
    refine ⟨S.toLeft, S.card_toLeft_le.trans hS, ?_⟩
    intro x
    obtain ⟨i, hi, hcov⟩ := (hgcd S).mp hspan (x, j)
    cases i with
    | inl s => exact ⟨s, mem_toLeft.mpr hi, by simpa [covers] using hcov⟩
    | inr l =>
      have he : l = j := by simpa [covers] using hcov
      exact (hj (he ▸ hi)).elim
  · rintro ⟨T, hT, hcov⟩
    refine ⟨T.map Function.Embedding.inl, by simpa using hT, (hgcd _).mpr ?_⟩
    intro x
    obtain ⟨i, hi, hx⟩ := hcov x.1
    exact ⟨.inl i, mem_map.mpr ⟨i, hi, rfl⟩, by simp [covers, hx]⟩
