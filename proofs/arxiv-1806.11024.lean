import OMAStatements.S_arxiv_1806_11024

open Matrix OMA.S_arxiv_1806_11024
open scoped BigOperators Function

private theorem jordan_succ {R : Type} [Semiring R] {n : ℕ}
    (f : Fin (n + 1) → R) (i : Fin n) :
    ((1 + jordanStep R (n + 1)) *ᵥ f) i.castSucc = f i.castSucc + f i.succ := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i.succ]
  · simp [jordanStep]
  · intro j _ hne
    have hv : j.val ≠ i.val + 1 := fun he => hne (Fin.ext he)
    simp [jordanStep, hv]
  · simp

private theorem jordan_last {R : Type} [Semiring R] {n : ℕ}
    (f : Fin (n + 1) → R) :
    ((1 + jordanStep R (n + 1)) *ᵥ f) (Fin.last n) = f (Fin.last n) := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  suffices h : (jordanStep R (n + 1) *ᵥ f) (Fin.last n) = 0 by rw [h, add_zero]
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  have hv : j.val ≠ n + 1 := Nat.ne_of_lt j.isLt
  simp [jordanStep, hv]

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_11024.main := by
  intro p _ K _ _ m n _ A _ f
  constructor
  · intro h
    have hrec (i : Fin n) : f i.succ = delta A (f i.castSucc) := by
      have hv := h i.castSucc
      rw [jordan_succ] at hv
      unfold delta
      linear_combination -hv
    have hz : delta A (f (Fin.last n)) = 0 := by
      have hv := h (Fin.last n)
      rw [jordan_last] at hv
      simp [delta, hv]
    have hvalues (i : Fin (n + 1)) : f i = ((delta A)^[i.val]) (f 0) := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        rw [hrec, ih]
        change _ = ((delta A)^[i.val + 1]) (f 0)
        rw [Function.iterate_succ_apply', Fin.val_castSucc]
    refine ⟨f 0, ?_, hvalues⟩
    rw [Function.iterate_succ_apply']
    have hlast := hvalues (Fin.last n)
    change f (Fin.last n) = ((delta A)^[n]) (f 0) at hlast
    rwa [← hlast]
  · rintro ⟨g, hg, hvalues⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [jordan_last]
      rw [Function.iterate_succ_apply'] at hg
      have hlast := hvalues (Fin.last n)
      change f (Fin.last n) = ((delta A)^[n]) g at hlast
      rw [← hlast] at hg
      exact sub_eq_zero.mp hg
    · rw [jordan_succ]
      have hs := hvalues j.succ
      have hc := hvalues j.castSucc
      change f j.succ = ((delta A)^[j.val + 1]) g at hs
      change f j.castSucc = ((delta A)^[j.val]) g at hc
      rw [Function.iterate_succ_apply', ← hc] at hs
      rw [hs]
      unfold delta
      abel
