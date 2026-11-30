import OMAStatements.S_mo_231789
import Mathlib

open OMA.S_mo_231789 MvPolynomial

private theorem along_zero {k : Type*} [Field k] {n : ℕ} (p v : Fin (n + 1) → k) :
    (Polynomial.evalRingHom 0).comp (along p v) = MvPolynomial.eval p := by
  ext a <;> simp [along]

theorem OMA.solution : type_of% @OMA.S_mo_231789.main := by
  intro k _ _ n q E G hq hi _ _ hd hl
  classical
  choose v hvq hv using hl
  let P := fun f : MvPolynomial (Fin (n + 1)) k =>
    ∀ p (hp : p ∈ G), along p (v p hp) f = 0
  have hdq := hq.totalDegree hi.ne_zero
  have hz (m : ℕ) : ∀ f : MvPolynomial (Fin (n + 1)) k,
      f.totalDegree = m → P f → f = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro f hm hf
      have hvf : ∀ p ∈ G, MvPolynomial.eval p f = 0 := by
        intro p hp
        rw [← along_zero p (v p hp), RingHom.comp_apply, hf p hp, map_zero]
      obtain ⟨g, rfl⟩ := hd f hvf
      by_cases hg : g = 0
      · simp [hg]
      have hdeg := totalDegree_mul_of_isDomain hi.ne_zero hg
      rw [hdq, hm] at hdeg
      have hPg : P g := by
        intro p hp
        have h := hf p hp
        rw [map_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (hvq p hp)
      exact (hg (ih g.totalDegree (by omega) g rfl hPg)).elim
  intro f hf
  exact hz f.totalDegree f rfl (fun p hp => hv p hp f hf)
