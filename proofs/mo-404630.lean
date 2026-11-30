import OMAStatements.S_mo_404630

open CategoryTheory OMA.S_mo_404630

theorem OMA.solution : type_of% @OMA.S_mo_404630.main := by
  classical
  rintro ⟨m, hfaith, hsurj⟩
  have hnon (j : ℕ) : Nontrivial (m j) := by
    by_contra! hsub
    let a : Families := fun _ => ModuleCat.of ℚ ℚ
    let p : a ⟶ a := fun i => if i = j then 0 else 𝟙 (a i)
    let F := coyoneda.obj (Opposite.op m)
    have hmaps : F.map (𝟙 a) = F.map p := by
      apply ConcreteCategory.hom_ext
      intro g
      change ((g : m ⟶ a) ≫ 𝟙 a) = g ≫ p
      funext i
      change g i ≫ 𝟙 (a i) = g i ≫ p i
      by_cases hi : i = j
      · subst i
        have hg : g j = 0 := by
          ext x
          rw [Subsingleton.elim x 0]
          simp
        rw [hg]
        simp
      · rw [show p i = 𝟙 (a i) by simp [p, hi]]
    have h : 𝟙 a = p := hfaith.map_injective hmaps
    have hj := congrFun h j
    change 𝟙 (a j) = p j at hj
    have h' : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := by simpa [p, a] using hj
    have hv := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f (1 : ℚ)) h'
    simp at hv
  obtain ⟨f, hf⟩ := hsurj (fun i => 𝟙 (m i))
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset f.support
  have hz : f j = 0 := DFinsupp.notMem_support_iff.mp hj
  have h := congrFun hf j
  change f j = 𝟙 (m j) at h
  have hId : 𝟙 (m j) = 0 := h.symm.trans hz
  let _ := hnon j
  obtain ⟨x, hx⟩ := exists_ne (0 : m j)
  exact hx (by simpa using congrArg (fun g : m j ⟶ m j => g x) hId)
