import OMAStatements.S_mo_247982


theorem OMA.solution : type_of% @OMA.S_mo_247982.main := by
  intro p hp
  by_cases h : p = 2
  · subst p
    refine ⟨⟨⟨by decide, 3, by decide, by decide, by decide⟩, ?_⟩,
      3, by decide, by decide, by decide, by decide⟩
    intro k hk
    change 3 ≤ k
    obtain ⟨hk, d, hd₁, hproper, hdvd⟩ := hk
    by_contra! hlt
    have hprime : (2 ^ k + 1).Prime := by
      interval_cases k <;> decide
    rcases (Nat.dvd_prime hprime).mp hdvd with e | e <;> omega
  · simp only [if_neg h]
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two h
    have hproper : 2 < p ^ 1 + 1 := by
      rw [pow_one]
      have := hp.two_le
      omega
    have hdvd : 2 ∣ p ^ 1 + 1 := by
      rw [pow_one]
      exact ⟨m + 1, by omega⟩
    exact ⟨⟨⟨by decide, 2, by decide, hproper, hdvd⟩, fun _ hk => hk.1⟩,
      2, by decide, by decide, hproper, hdvd⟩
