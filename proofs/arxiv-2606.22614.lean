import OMAStatements.S_arxiv_2606_22614

open OMA.S_arxiv_2606_22614

private theorem stepToward {k : ℕ} (p v : Fin k) (h : p ≠ v) :
    ∃ w : Fin k, gap w.val v.val = 1 ∧ gap p.val w.val + 1 = gap p.val v.val := by
  have hne : p.val ≠ v.val := fun he => h (Fin.ext he)
  by_cases hlt : v.val < p.val
  · refine ⟨⟨v.val + 1, by omega⟩, ?_, ?_⟩ <;> dsimp [gap] <;> omega
  · refine ⟨⟨v.val - 1, by omega⟩, ?_, ?_⟩ <;> dsimp [gap] <;> omega

private theorem gap_step_le (p v w : ℕ) (h : gap v w = 1) :
    gap p v ≤ gap p w + 1 := by
  unfold gap at *
  omega

private theorem cone_upper {m n : ℕ} (h : Cell m n → ℤ)
    (hu : ∀ x y, Adj x y → h y = h x + 1 ∨ h x = h y + 1) (p v : Cell m n) :
    h v ≤ h p + (manhattan p v : ℤ) := by
  generalize hd : manhattan p v = d
  induction d using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_cases he : v = p
    · subst v
      omega
    have hstep : ∃ w, Adj w v ∧ manhattan p w + 1 = d := by
      by_cases hrow : p.1 = v.1
      · have hcol : p.2 ≠ v.2 := by
          intro hc
          exact he (Prod.ext hrow.symm hc.symm)
        obtain ⟨w, hw, hdw⟩ := stepToward p.2 v.2 hcol
        refine ⟨(v.1, w), Or.inr ⟨rfl, hw⟩, ?_⟩
        unfold manhattan at *
        change gap p.1.val v.1.val + gap p.2.val w.val + 1 = d
        omega
      · obtain ⟨w, hw, hdw⟩ := stepToward p.1 v.1 hrow
        refine ⟨(w, v.2), Or.inl ⟨hw, rfl⟩, ?_⟩
        unfold manhattan at *
        change gap p.1.val w.val + gap p.2.val v.2.val + 1 = d
        omega
    obtain ⟨w, hw, hdw⟩ := hstep
    have hbound := ih (manhattan p w) (by omega) w rfl
    rcases hu w v hw with hhv | hhw <;> omega

private theorem maxInLine {k : ℕ} (hk : 2 ≤ k) (p v : Fin k) :
    (∀ w : Fin k, gap v.val w.val = 1 → gap p.val w.val < gap p.val v.val) ↔
      AtEnd v ∧ v ≠ p := by
  constructor
  · intro h
    have hleft : ¬ (0 < v.val ∧ v.val ≤ p.val) := by
      rintro ⟨hv, hp⟩
      let w : Fin k := ⟨v.val - 1, by omega⟩
      have hgap : gap v.val w.val = 1 := by dsimp [w, gap]; omega
      have hlt := h w hgap
      dsimp [w, gap] at hlt
      omega
    have hright : ¬ (v.val + 1 < k ∧ p.val ≤ v.val) := by
      rintro ⟨hv, hp⟩
      let w : Fin k := ⟨v.val + 1, hv⟩
      have hgap : gap v.val w.val = 1 := by dsimp [w, gap]; omega
      have hlt := h w hgap
      dsimp [w, gap] at hlt
      omega
    refine ⟨by unfold AtEnd; omega, ?_⟩
    rintro rfl
    omega
  · rintro ⟨hend, hne⟩ w hw
    have hval : v.val ≠ p.val := fun he => hne (Fin.ext he)
    unfold AtEnd at hend
    unfold gap at *
    omega

private theorem ends {k : ℕ} (hk : 2 ≤ k) (p : Fin k) : by
    classical
    exact (Finset.univ.filter (fun v : Fin k => AtEnd v ∧ v ≠ p)).card = endCount p := by
  classical
  let lo : Fin k := ⟨0, by omega⟩
  let hi : Fin k := ⟨k - 1, by omega⟩
  have hne : lo ≠ hi := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [lo, hi] at hv
    omega
  have hmem (v : Fin k) : v ∈ ({lo, hi} : Finset (Fin k)) ↔ AtEnd v := by
    simp only [Finset.mem_insert, Finset.mem_singleton, AtEnd]
    constructor
    · rintro (rfl | rfl) <;> dsimp [lo, hi] <;> omega
    · rintro (h | h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by dsimp [hi]; omega))
  have hfilter : (Finset.univ.filter (fun v : Fin k => AtEnd v ∧ v ≠ p)) =
      ({lo, hi} : Finset (Fin k)).erase p := by
    ext v
    simp [hmem, and_comm]
  rw [hfilter]
  unfold endCount
  by_cases h : AtEnd p
  · rw [if_pos h, Finset.card_erase_of_mem ((hmem p).2 h)]
    simp [hne]
  · rw [if_neg h, Finset.erase_eq_of_notMem (mt (hmem p).1 h)]
    simp [hne]

private theorem oneApex {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : Cell m n → ℤ)
    (hu : ∀ x y, Adj x y → h y = h x + 1 ∨ h x = h y + 1) (p : Cell m n)
    (hunique : ∀ v, IsGridMin h v → v = p) :
    (∀ v, h v = h p + (manhattan p v : ℤ)) ∧
      (localMaxima h).card = endCount p.1 * endCount p.2 := by
  classical
  have hlow (v : Cell m n) : h p + (manhattan p v : ℤ) ≤ h v := by
    by_contra! hf
    let bad := Finset.univ.filter (fun v => h v < h p + (manhattan p v : ℤ))
    obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image bad h ⟨v, by simp [bad, hf]⟩
    have hwb : h w < h p + (manhattan p w : ℤ) := (Finset.mem_filter.mp hw).2
    have hwne : w ≠ p := by
      rintro rfl
      simp [manhattan, gap] at hwb
    have hnot : ¬ IsGridMin h w := fun hwmin => hwne (hunique w hwmin)
    unfold IsGridMin at hnot
    push Not at hnot
    obtain ⟨z, hwz, hzw⟩ := hnot
    have hre := hu w z hwz
    have hd : manhattan p w ≤ manhattan p z + 1 := by
      unfold manhattan
      rcases hwz with ⟨hwz, he⟩ | ⟨he, hwz⟩
      · rw [he]
        have := gap_step_le p.1.val w.1.val z.1.val hwz
        omega
      · rw [he]
        have := gap_step_le p.2.val w.2.val z.2.val hwz
        omega
    have hzbad : z ∈ bad := by
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      omega
    have := hmin z hzbad
    omega
  have hcone (v : Cell m n) : h v = h p + (manhattan p v : ℤ) :=
    le_antisymm (cone_upper h hu p v) (hlow v)
  have hmax (v : Cell m n) : IsGridMax h v ↔
      (AtEnd v.1 ∧ v.1 ≠ p.1) ∧ (AtEnd v.2 ∧ v.2 ≠ p.2) := by
    constructor
    · intro hv
      refine ⟨(maxInLine hm p.1 v.1).1 ?_, (maxInLine hn p.2 v.2).1 ?_⟩
      · intro i hi
        have hh := hv (i, v.2) (Or.inl ⟨hi, rfl⟩)
        rw [hcone (i, v.2), hcone v] at hh
        change h p + (↑(gap p.1.val i.val + gap p.2.val v.2.val) : ℤ) <
          h p + (manhattan p v : ℤ) at hh
        unfold manhattan at hh
        omega
      · intro j hj
        have hh := hv (v.1, j) (Or.inr ⟨rfl, hj⟩)
        rw [hcone (v.1, j), hcone v] at hh
        change h p + (↑(gap p.1.val v.1.val + gap p.2.val j.val) : ℤ) <
          h p + (manhattan p v : ℤ) at hh
        unfold manhattan at hh
        omega
    · rintro ⟨hrow, hcol⟩ w hw
      rw [hcone w, hcone v]
      unfold manhattan
      rcases hw with ⟨hd, he⟩ | ⟨he, hd⟩
      · rw [he]
        have := (maxInLine hm p.1 v.1).2 hrow w.1 hd
        omega
      · rw [he]
        have := (maxInLine hn p.2 v.2).2 hcol w.2 hd
        omega
  refine ⟨hcone, ?_⟩
  have hprod : localMaxima h =
      (Finset.univ.filter (fun i : Fin m => AtEnd i ∧ i ≠ p.1)) ×ˢ
      (Finset.univ.filter (fun j : Fin n => AtEnd j ∧ j ≠ p.2)) := by
    ext v
    simp [localMaxima, hmax]
  rw [hprod, Finset.card_product, ends hm, ends hn]

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_22614.main := by
  intro m n hm hn h _ hu
  constructor
  · intro p _ hp
    exact oneApex hm hn h hu p hp
  · intro p _ hp
    let negH := fun v => -h v
    have hmin (v : Cell m n) : IsGridMin negH v ↔ IsGridMax h v := by
      simp [IsGridMin, IsGridMax, negH]
    have hunit : ∀ x y, Adj x y → negH y = negH x + 1 ∨ negH x = negH y + 1 := by
      intro x y hxy
      dsimp [negH]
      rcases hu x y hxy with hh | hh
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    obtain ⟨hc, hnmax⟩ := oneApex hm hn negH hunit p (fun v hv => hp v ((hmin v).1 hv))
    refine ⟨fun v => ?_, ?_⟩
    · have hh := hc v
      dsimp [negH] at hh
      omega
    · have hf : localMinima h = localMaxima negH := by
        classical
        ext v
        simp [localMinima, localMaxima, IsGridMin, IsGridMax, negH]
      simpa only [hf] using hnmax
