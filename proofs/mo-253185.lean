import OMAStatements.S_mo_253185

open OMA.S_mo_253185
open scoped BigOperators

private theorem maximum_is_greedy {n : ℕ} {G : Fin n → Fin n → ℕ}
    {p : Equiv.Perm (Fin n)}
    (hp : ∀ q, toLex (degrees G q) ≤ toLex (degrees G p)) :
    MaxDegreeOrder G p := by
  intro i j hij
  by_contra! h
  let e := Equiv.swap i j
  have hs (k : Fin n) (hk : k ≤ i) (a : Fin n) : k ≤ e a ↔ k ≤ a := by
    by_cases hai : a = i
    · subst a
      simp [e, hk, hk.trans hij]
    by_cases haj : a = j
    · subst a
      simp [e, hk, hk.trans hij]
    rw [show e a = a from Equiv.swap_apply_of_ne_of_ne hai haj]
  have hr (k : Fin n) (hk : k ≤ i) (v : Fin n) :
      remainingDegree G (p * e) k v = remainingDegree G p k v := by
    unfold remainingDegree
    calc
      _ = ∑ a : Fin n, if k ≤ e a then G v (p (e a)) else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        simp only [Equiv.Perm.mul_apply, hs k hk a]
      _ = _ := Equiv.sum_comp e (fun a => if k ≤ a then G v (p a) else 0)
  have hlt : toLex (degrees G p) < toLex (degrees G (p * e)) := by
    refine ⟨i, ?_, ?_⟩
    · intro k hk
      change degrees G p k = degrees G (p * e) k
      simp only [degrees, Equiv.Perm.mul_apply]
      rw [hr k hk.le, show e k = k from
        Equiv.swap_apply_of_ne_of_ne hk.ne ((hk.trans_le hij).ne)]
    · change degrees G p i < degrees G (p * e) i
      simp only [degrees, Equiv.Perm.mul_apply]
      rw [hr i le_rfl, show e i = j from Equiv.swap_apply_left i j]
      exact h
  exact (not_lt_of_ge (hp (p * e))) hlt

theorem OMA.solution : type_of% @OMA.S_mo_253185.main := by
  classical
  intro n d
  constructor
  · rintro ⟨G, p, hsym, hdiag, _, hdp, hmax⟩
    obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ
      (fun q => toLex (degrees G q)) ⟨1, Finset.mem_univ _⟩
    have hr' (q : Equiv.Perm (Fin n)) :
        toLex (degrees G q) ≤ toLex (degrees G r) := hr q (Finset.mem_univ _)
    have hglobal (q : Equiv.Perm (Fin n)) : toLex (degrees G q) ≤ toLex d :=
      (hr' q).trans (hmax r (maximum_is_greedy hr'))
    have hd (i : Fin n) : remainingDegree G p i (p i) = d i := congrFun hdp i
    let a (i j : Fin n) (hij : i < j) : Fin (d i + 1) :=
      ⟨G (p i) (p j), Nat.lt_succ_of_le (by
        rw [← hd i]
        unfold remainingDegree
        have hle := Finset.single_le_sum
          (f := fun k : Fin n => if i ≤ k then G (p i) (p k) else 0)
          (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
        simpa [hij.le] using hle)⟩
    have ha (i j : Fin n) : edgeWeight a i j = G (p i) (p j) := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [edgeWeight, hij, a]
      · simp [edgeWeight, hdiag]
      · simp [edgeWeight, hji, hji.not_gt, a, hsym (p j) (p i)]
    refine ⟨a, ?_, ?_⟩
    · intro i
      refine Eq.trans ?_ (hd i)
      unfold remainingDegree
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.le, a]
      · simp [hdiag]
      · simp [hji.not_ge, hji.not_gt]
    · intro q
      have hq : degrees (edgeWeight a) q = degrees G (p * q) := by
        funext i
        simp only [degrees, remainingDegree, Equiv.Perm.mul_apply, ha]
      rw [hq]
      exact hglobal _
  · rintro ⟨a, ha, hmax⟩
    let G := edgeWeight a
    have hd : degrees G 1 = d := by
      funext i
      rw [← ha i]
      unfold degrees remainingDegree
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [G, edgeWeight, hij, hij.le]
      · simp [G, edgeWeight]
      · simp [hji.not_ge, hji.not_gt]
    refine ⟨G, 1, ?_, ?_, maximum_is_greedy (by simpa only [hd] using hmax), hd,
      fun q _ => hmax q⟩
    · intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [G, edgeWeight, hij, hij.not_gt]
      · rfl
      · simp [G, edgeWeight, hji, hji.not_gt]
    · intro i
      simp [G, edgeWeight]
