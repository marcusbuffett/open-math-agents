import OMAStatements.S_mo_127913

open OMA.S_mo_127913

private theorem even_steps {I : Type*} (f σ : Equiv.Perm I) (n : ℕ) (i : I) :
    ((alternate f σ) ^ (2*n)) (Sum.inl i) = Sum.inl ((σ ^ n) i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2*n by omega, pow_add, Equiv.Perm.mul_apply, ih,
        pow_two, Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      simp [alternate]

private theorem alternate_cycle {I : Type*} (f σ : Equiv.Perm I) :
    visitsAll (alternate f σ) ↔ visitsAll σ := by
  let X := alternate f σ
  constructor
  · intro h i j
    obtain ⟨n, hn⟩ := h (Sum.inl i) (Sum.inl j)
    change (X ^ n) (Sum.inl i) = Sum.inl j at hn
    have he : n = 2 * (n / 2) ∨ n = 1 + 2 * (n / 2) := by omega
    rcases he with he | ho
    · rw [he, even_steps f σ] at hn
      exact ⟨n / 2, Sum.inl.inj hn⟩
    · rw [ho, pow_add, Equiv.Perm.mul_apply, even_steps f σ, pow_one] at hn
      cases hn
  · intro h i j
    have hleft (i : I) (j : I ⊕ I) : ∃ n : ℕ, (X ^ n) (Sum.inl i) = j := by
      cases j with
      | inl j =>
          obtain ⟨n, hn⟩ := h i j
          exact ⟨2*n, by rw [even_steps f σ, hn]⟩
      | inr j =>
          obtain ⟨n, hn⟩ := h i (f.symm j)
          refine ⟨1 + 2*n, ?_⟩
          rw [pow_add, Equiv.Perm.mul_apply, even_steps f σ, hn, pow_one]
          simp [X, alternate]
    cases i with
    | inl i => exact hleft i j
    | inr i =>
        obtain ⟨n, hn⟩ := hleft (σ (f.symm i)) j
        refine ⟨n + 1, ?_⟩
        rw [pow_succ, Equiv.Perm.mul_apply]
        exact hn

private theorem alternate_represents {I : Type*} (X : Equiv.Perm (I ⊕ I))
    (hX : switchesParity X) : ∃ f σ : Equiv.Perm I, X = alternate f σ := by
  classical
  choose f hf using hX.1
  choose g hg using hX.2
  have hfi : Function.Injective f := by
    intro x y h
    exact Sum.inl.inj (X.injective (by rw [hf, hf, h]))
  have hgi : Function.Injective g := by
    intro x y h
    exact Sum.inr.inj (X.injective (by rw [hg, hg, h]))
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := X.surjective (Sum.inr y)
    cases x with
    | inl x => exact ⟨x, Sum.inr.inj ((hf x).symm.trans hx)⟩
    | inr x => rw [hg] at hx; cases hx
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := X.surjective (Sum.inl y)
    cases x with
    | inl x => rw [hf] at hx; cases hx
    | inr x => exact ⟨x, Sum.inl.inj ((hg x).symm.trans hx)⟩
  let F : Equiv.Perm I := Equiv.ofBijective f ⟨hfi, hfs⟩
  let G : Equiv.Perm I := Equiv.ofBijective g ⟨hgi, hgs⟩
  refine ⟨F, F.trans G, ?_⟩
  ext x
  cases x with
  | inl x => exact hf x
  | inr x =>
      change X (Sum.inr x) = Sum.inl (G (F (F.symm x)))
      rw [F.apply_symm_apply]
      exact hg x

theorem OMA.solution : type_of% @OMA.S_mo_127913.main := by
  intro m A B X
  constructor
  · rintro ⟨hcycle, hparity, heq⟩
    obtain ⟨f, σ, rfl⟩ := alternate_represents X hparity
    exact ⟨f, σ, (alternate_cycle f σ).mp hcycle, rfl, by
      rw [pow_two, mul_assoc, ← mul_assoc (alternate f σ), heq]⟩
  · rintro ⟨f, σ, hcycle, rfl, hsq⟩
    refine ⟨(alternate_cycle f σ).mpr hcycle, ⟨?_, ?_⟩, ?_⟩
    · exact fun i => ⟨f i, rfl⟩
    · exact fun i => ⟨σ (f.symm i), rfl⟩
    · apply mul_left_cancel (a := A)
      simpa only [pow_two, mul_assoc] using hsq
