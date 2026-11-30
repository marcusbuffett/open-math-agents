import OMAStatements.S_mo_337578

open OMA.S_mo_337578

theorem OMA.solution : type_of% @OMA.S_mo_337578.main := by
  intro h
  obtain ⟨s, hs⟩ := h (fun component => Finsupp.single component 1)
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s.support
  have hzero : s i = 0 := Finsupp.notMem_support_iff.mp hi
  have hval : componentComparison s i i = 1 := by rw [hs, Finsupp.single_eq_same]
  rw [componentComparison, Finsupp.mapRange_apply, hzero] at hval
  exact zero_ne_one hval
