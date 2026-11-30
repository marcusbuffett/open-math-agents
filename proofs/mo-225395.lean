import OMAStatements.S_mo_225395

open OMA.S_mo_225395
open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225395.main) := by
  intro claim
  obtain ⟨N, hN⟩ := claim (3 / 4) (1 / 2) (by norm_num) (by norm_num)
  let m := 2 * (N + 4)
  have he : Even m := ⟨N + 4, by dsimp [m]; omega⟩
  obtain ⟨T, _, _, ⟨i, _, hlo, hhi, _⟩, _⟩ :=
    hN m (by dsimp [m]; omega) (by dsimp [m]; omega) he
  linarith
