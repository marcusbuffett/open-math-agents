import OMAStatements.S_arxiv_2309_01594

open OMA.S_arxiv_2309_01594

set_option maxRecDepth 4096 in
private theorem values :
    coefficient (0, 0) (0, 0) 0 = 2 ∧
    coefficient (1, 0) (1, 0) 0 = 3 ∧ coefficient (1, 0) (1, 0) 1 = 6 ∧
    coefficient (0, 2) (0, 2) 0 = 4 ∧ coefficient (0, 2) (0, 2) 1 = 16 ∧
    coefficient (0, 2) (0, 2) 2 = 48 ∧
    coefficient (0, 2) (0, 0) 0 = 1 / 3 ∧ coefficient (0, 2) (0, 0) 1 = 10 ∧
    coefficient (0, 2) (0, 0) 2 = 48 := by
  decide +kernel

private theorem noWeights : ¬ ∃ a, IsHomotopyOnContactGenerators a := by
  rintro ⟨a, ha⟩
  obtain ⟨v00, v10, v11, v20, v21, v22, v30, v31, v32⟩ := values
  -- Three diagonal coefficients fix the first three weights.
  -- The coefficient of θ_(0,0) in the image of θ_(0,2) contradicts them.
  have first := ha (0, 0) (0, 0)
  have second := ha (1, 0) (1, 0)
  have third := ha (0, 2) (0, 2)
  have cross := ha (0, 2) (0, 0)
  simp [Index.order, v00] at first
  have r2 : List.range 2 = [0, 1] := by decide
  have r3 : List.range 3 = [0, 1, 2] := by decide
  simp [Index.order, r2, v10, v11] at second
  simp [Index.order, r3, v20, v21, v22] at third
  simp [Index.order, r3, v30, v31, v32] at cross
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_01594.main) := by
  intro h
  exact noWeights ⟨_, h⟩
