import OMAStatements.S_mo_426031

open OMA.S_mo_426031
open scoped BigOperators

open Matrix
open scoped Matrix

private def complexStructure : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,-1,0,0; 1,0,0,0; 0,0,0,-1; 0,0,1,0]

private def conjugation : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0; 0,-1,0,0; 0,0,1,0; 0,0,0,-1]

private noncomputable def reflection (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0,-1,0,0; -1,0,0,0; 0,0,1,0; 0,0,0,1],
    !![0,1,0,0; 1,0,0,0; 0,0,1,0; 0,0,0,1],
    !![1,0,0,0; 0,1,0,0; 0,0,0,-1; 0,0,-1,0],
    !![1,0,0,0; 0,1,0,0; 0,0,0,1; 0,0,1,0]] i

private noncomputable def coordinate (i : Fin 4) : Fin 4 → ℝ :=
  Pi.basisFun ℝ (Fin 4) i

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426031.main) := by
  intro h
  have hj : complexStructure * complexStructure = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [complexStructure, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have ha : conjugation.transpose * conjugation = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [conjugation, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have hlin : linearPart complexStructure conjugation = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [linearPart, complexStructure, conjugation, Matrix.mul_apply, Fin.sum_univ_succ]
  have he : ∀ i j, dotProduct (coordinate i) (coordinate j) = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [coordinate, Pi.basisFun_apply, Pi.single_apply, dotProduct, Fin.sum_univ_succ]
  have hr : ∀ i, (reflection i).transpose * reflection i = 1 ∧
      reflection i *ᵥ coordinate i = -(complexStructure *ᵥ coordinate i) ∧
      reflection i *ᵥ (complexStructure *ᵥ coordinate i) = -coordinate i ∧
      ∀ v, dotProduct v (coordinate i) = 0 →
        dotProduct v (complexStructure *ᵥ coordinate i) = 0 → reflection i *ᵥ v = v := by
    intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        norm_num [reflection, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
    · funext j
      fin_cases i <;> fin_cases j <;>
        norm_num [reflection, complexStructure, coordinate, Pi.basisFun_apply, Pi.single_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · funext j
      fin_cases i <;> fin_cases j <;>
        norm_num [reflection, complexStructure, coordinate, Pi.basisFun_apply, Pi.single_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · intro v h₁ h₂
      funext j
      fin_cases i <;> fin_cases j <;>
        norm_num [reflection, complexStructure, coordinate, Pi.basisFun_apply, Pi.single_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h₁ h₂ ⊢ <;>
        first | rfl | linarith!
  have hp : (List.ofFn reflection).prod * conjugation = -conjugation := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [List.ofFn_succ, reflection, conjugation, Matrix.mul_apply, Fin.sum_univ_succ]
  have hk : ∀ v, (linearPart complexStructure conjugation).transpose *ᵥ v = 0 ↔
      v ∈ Submodule.span ℝ (Set.range coordinate) := by
    intro v
    rw [hlin]
    unfold coordinate
    rw [(Pi.basisFun ℝ (Fin 4)).span_eq]
    simp
  have hbad := (h 4 4 complexStructure conjugation coordinate reflection hj ha
    (Pi.basisFun ℝ (Fin 4)).linearIndependent he hk hr).2.2
  rw [hp] at hbad
  apply hbad
  have hz : linearPart complexStructure (-conjugation) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [linearPart, complexStructure, conjugation, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [hz]
