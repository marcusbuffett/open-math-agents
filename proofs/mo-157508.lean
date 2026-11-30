import OMAStatements.S_mo_157508

open scoped Matrix BigOperators
open OMA.S_mo_157508

theorem OMA.solution : type_of% @OMA.S_mo_157508.main := by
  intro n A eig v hA _ hv hEig x t hx
  let E := Real.exp (-eig * t)
  have sumRate (i : Fin n) : (∑ j, mixingRate A v i j) = eig := by
    have h := congrFun hEig i
    change (∑ j, A i j * v j) = eig * v i at h
    simp only [mixingRate, ← Finset.sum_div, h]
    field_simp [(hv i).ne']
  have sumProfile (i : Fin n) :
      (∑ j, mixingRate A v i j * scaledProfile eig v x t j) =
        E * (A *ᵥ x t) i / v i := by
    change (∑ j, _) = E * (∑ j, A i j * x t j) / v i
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold mixingRate scaledProfile E
    field_simp [(hv i).ne', (hv j).ne']

  have hprofile (i : Fin n) : HasDerivAt (fun s => scaledProfile eig v x s i)
      (∑ j, mixingRate A v i j *
        (scaledProfile eig v x t j - scaledProfile eig v x t i)) t := by
    have hexp := ((hasDerivAt_const t (-eig)).mul (hasDerivAt_id t)).exp
    have hcalc : HasDerivAt (fun s => scaledProfile eig v x s i)
        ((E * (-eig) * x t i + E * (A *ᵥ x t) i) / v i) t := by
      simpa [scaledProfile, E, add_comm, mul_comm] using (hexp.mul (hx i)).div_const (v i)
    convert hcalc using 1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [sumRate, sumProfile]
    unfold scaledProfile E
    ring
  refine ⟨hprofile, ?_, ?_⟩
  · intro i hi
    rw [(hprofile i).deriv]
    apply Finset.sum_nonpos
    intro j _
    by_cases he : i = j
    · simp [he]
    · exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (mul_nonneg (hA i j he) (hv j).le) (hv i).le) (sub_nonpos.mpr (hi j))
  · intro i hi
    rw [(hprofile i).deriv]
    apply Finset.sum_nonneg
    intro j _
    by_cases he : i = j
    · simp [he]
    · exact mul_nonneg
        (div_nonneg (mul_nonneg (hA i j he) (hv j).le) (hv i).le) (sub_nonneg.mpr (hi j))
