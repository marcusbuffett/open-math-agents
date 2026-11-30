import OMAStatements.S_mo_237475

open OMA.S_mo_237475

theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    ext i
    fin_cases i <;> simp [bracket, Fin.isValue] <;> ring
  · intro q a b
    ext i
    fin_cases i <;> simp [bracket, Fin.isValue] <;> ring
  · intro a b
    ext i
    fin_cases i <;> simp [bracket, Fin.isValue] <;> ring
  · intro a b c
    ext i
    fin_cases i <;> simp [bracket, Fin.isValue]
  · refine ⟨![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ?_⟩
    intro h
    have he := congrFun h 2
    change (1 * 1 - 0 * 0 : ℚ) = 0 at he
    norm_num at he
  · intro a b c
    simp [pairing]
    ring
  · intro q a b
    simp [pairing]
    ring
  · intro a b
    unfold pairing
    ring
  · intro a b c
    simp [pairing, bracket, Fin.isValue]
    ring
  · intro a b ha hb
    simp [Left, bracket, Fin.isValue, ha.2.2, hb.2.2]
  · intro a b ha hb
    simp [Right, bracket, Fin.isValue, ha.1, ha.2.1, hb.1, hb.2.1]
  · intro a
    refine ⟨![a 0, a 1, a 2, 0, 0, 0], ![0, 0, 0, a 3, a 4, a 5], ?_, ?_, ?_⟩
    · simp [Left, Fin.isValue]
    · simp [Right, Fin.isValue]
    · ext i
      fin_cases i <;> simp [Fin.isValue]
  · rintro a ⟨⟨h3, h4, h5⟩, h0, h1, h2⟩
    ext i
    fin_cases i <;> assumption
  · intro a
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [pairing, Fin.isValue] using h ![1, 0, 0, 0, 0, 0] (by simp [Left, Fin.isValue])
      · simpa [pairing, Fin.isValue] using h ![0, 1, 0, 0, 0, 0] (by simp [Left, Fin.isValue])
      · simpa [pairing, Fin.isValue] using h ![0, 0, 1, 0, 0, 0] (by simp [Left, Fin.isValue])
    · rintro ⟨ha3, ha4, ha5⟩ b ⟨hb3, hb4, hb5⟩
      simp [pairing, ha3, ha4, ha5, hb3, hb4, hb5]
  · intro a
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [pairing, Fin.isValue] using h ![0, 0, 0, 1, 0, 0] (by simp [Right, Fin.isValue])
      · simpa [pairing, Fin.isValue] using h ![0, 0, 0, 0, 1, 0] (by simp [Right, Fin.isValue])
      · simpa [pairing, Fin.isValue] using h ![0, 0, 0, 0, 0, 1] (by simp [Right, Fin.isValue])
    · rintro ⟨ha0, ha1, ha2⟩ b ⟨hb0, hb1, hb2⟩
      simp [pairing, ha0, ha1, ha2, hb0, hb1, hb2]
