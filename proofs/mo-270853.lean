import OMAStatements.S_mo_270853

open OMA.S_mo_270853
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_270853.main := by
  intro m n a b hmn _
  classical
  dsimp only
  let v : Fin m → ℂ := fun i => Complex.exp ((Complex.I - 1) * (a i : ℂ))
  have formula (h : ∀ i j, v i = v j → b i = b j)
      (s : Finset ℂ) (hs : ∀ z, z ∈ s ↔ ∃ i, v i = z) (i : Fin m) :
      ∑ j : Fin (n + 1), v i ^ j.val *
        (Lagrange.interpolate s id (nodeValue v b)).coeff j.val = b i := by
    let p := Lagrange.interpolate s id (nodeValue v b)
    have hs' : s = Finset.univ.image v := by
      ext z
      simp [hs]
    have hc : s.card ≤ m := by
      rw [hs']
      exact Finset.card_image_le.trans_eq (by simp)
    have hdp : p.degree < (s.card : WithBot ℕ) :=
      Lagrange.degree_interpolate_lt (nodeValue v b) (Set.injOn_id (s : Set ℂ))
    have hn : (s.card : WithBot ℕ) ≤ ((n + 1 : ℕ) : WithBot ℕ) :=
      WithBot.coe_le_coe.mpr (show s.card ≤ n + 1 by omega)
    have hd : p.degree < ((n + 1 : ℕ) : WithBot ℕ) := hdp.trans_le hn
    have hnd : p.natDegree < n + 1 := by
      by_cases hp : p = 0
      · simp [hp]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr hd
    have he : p.eval (v i) = b i := by
      have hi : ∃ j, v j = v i := ⟨i, rfl⟩
      have heval := Lagrange.eval_interpolate_at_node
        (v := id) (nodeValue v b) (Set.injOn_id (s : Set ℂ)) ((hs (v i)).mpr hi)
      have hp' : p.eval (v i) = nodeValue v b (v i) := heval
      rw [hp', nodeValue, dif_pos hi]
      exact h _ _ hi.choose_spec
    rw [Polynomial.eval_eq_sum_range' hnd] at he
    rw [← Fin.sum_univ_eq_sum_range] at he
    simpa only [mul_comm] using he
  constructor
  · rintro ⟨x, hx⟩
    have h (i j : Fin m) (e : v i = v j) : b i = b j := by
      rw [← hx i, ← hx j]
      change (∑ k : Fin (n + 1), v i ^ k.val * x k) = ∑ k : Fin (n + 1), v j ^ k.val * x k
      rw [e]
    exact ⟨h, formula h⟩
  · rintro ⟨_, h⟩
    let s := Finset.univ.image v
    exact ⟨fun j => (Lagrange.interpolate s id (nodeValue v b)).coeff j.val, h s (by simp [s, v])⟩
