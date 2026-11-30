import OMAStatements.S_mo_380203

open OMA.S_mo_380203

private theorem word_append {ι K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (F : ι → V →ₗ[K] V) (u w : List ι) (z : V) :
    word F (u ++ w) z = word F u (word F w z) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [word, ih]

theorem OMA.solution : type_of% @OMA.S_mo_380203.main := by
  intro ι K V _ _ _ _ a highest E F H v hvE hvH hEF hHF
  have weight (i : ι) (w : List ι) :
      H i (word F w v) = (highest i - (w.map (a i)).sum) • word F w v := by
    induction w with
    | nil => simpa [word] using hvH i
    | cons j w ih =>
      simp only [word, LinearMap.comp_apply, List.map_cons, List.sum_cons, hHF, ih,
        LinearMap.map_smul, ← sub_smul]
      congr 1
      ring
  have raising (i : ι) (w : List ι) :
      E i (word F w v) =
        ((commute a highest i w).map fun t => t.1 • word F t.2 v).sum := by
    induction w with
    | nil => simpa [word, commute] using hvE i
    | cons j w ih =>
      by_cases hij : i = j
      · subst j
        simp [word, hEF, ih, commute, weight, map_list_sum, List.map_map, Function.comp_def]
      · simp [word, hEF, ih, commute, hij, map_list_sum, List.map_map, Function.comp_def]
  have lengths (i : ι) (w : List ι) (t : K × List ι)
      (ht : t ∈ commute a highest i w) : t.2.length + 1 = w.length := by
    induction w generalizing t with
    | nil => simp [commute] at ht
    | cons j w ih =>
      rw [commute, List.mem_append] at ht
      rcases ht with h | h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        simpa using ih p hp
      · split at h
        · simp only [List.mem_singleton] at h
          subst t
          rfl
        · simp at h
  have formula (u w : List ι) (hw : u.length = w.length) :
      word E u.reverse (word F w v) = coefficient a highest u w • v := by
    induction u generalizing w with
    | nil =>
      have : w = [] := List.length_eq_zero_iff.mp hw.symm
      subst w
      simp [word, coefficient]
    | cons i u ih =>
      rw [List.reverse_cons, word_append]
      simp only [word, LinearMap.comp_apply, LinearMap.id_apply, raising, map_list_sum,
        coefficient, List.sum_smul, List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro t ht
      rw [LinearMap.map_smul, ih t.2 (by have hh := lengths i w t ht; simp at hw; omega),
        smul_smul]
  intro u w h
  simpa using formula u.reverse w (by simpa using h)
