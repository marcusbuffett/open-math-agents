import OMAStatements.S_mo_463279

open OMA.S_mo_463279

open CategoryTheory CategoryTheory.MonoidalCategory

private theorem eq_of_at_one {Ω : Type} [MulAction M Ω] {f g : M → Ω}
    (hf : Equivariant f) (hg : Equivariant g) (h : f 1 = g 1) (b : M) :
    f b = g b := by
  rw [← mul_one b, hf, hg, h]

theorem OMA.solution : type_of% @OMA.S_mo_463279.main := by
  refine ⟨inferInstance, ?_, ?_⟩
  · refine ⟨id, fun _ => 0, ?_, ?_, ?_⟩
    · intro a b
      rfl
    · intro a b
      change 0 = a * 0
      rw [mul_zero]
    · intro h
      exact one_ne_zero (congrFun h 1)
  · intro Ω _ truth hclass
    obtain ⟨f, hf, hf'⟩ := hclass (∅ : Set M) (by simp)
    obtain ⟨g, hg, hg'⟩ := hclass ({0} : Set M) (by simp)
    obtain ⟨h, hh, hh'⟩ := hclass (Set.univ : Set M) (by simp)
    have hfg : f 1 ≠ g 1 := by
      intro hfg
      exact Set.notMem_empty 0 ((hf' 0).mp (eq_of_at_one hf hg hfg 0 |>.trans
        ((hg' 0).mpr (Set.mem_singleton 0))))
    have hfh : f 1 ≠ h 1 := by
      intro hfh
      exact Set.notMem_empty 1 ((hf' 1).mp (hfh.trans ((hh' 1).mpr (Set.mem_univ 1))))
    have hgh : g 1 ≠ h 1 := by
      intro hgh
      exact one_ne_zero (Set.mem_singleton_iff.mp ((hg' 1).mp
        (hgh.trans ((hh' 1).mpr (Set.mem_univ 1)))))
    rintro ⟨e⟩
    have noThree : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
    rcases noThree (e (f 1)) (e (g 1)) (e (h 1)) with eq | eq | eq
    · exact hfg (e.injective eq)
    · exact hfh (e.injective eq)
    · exact hgh (e.injective eq)
