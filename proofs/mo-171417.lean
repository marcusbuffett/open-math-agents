import OMAStatements.S_mo_171417
import Mathlib

open OMA.S_mo_171417

open scoped Manifold

theorem OMA.solution : type_of% @OMA.S_mo_171417.main := by
  intro H G E F MH MG _ _ _ _ _ _ _ _ I J _ _ _ _ φ h g hd v
  have hH : (fun x : H => productConj φ h g (x, 1)) =
      fun x : H => (h * φ g x * h⁻¹, (1 : G)) := by
    funext x
    apply Prod.ext
    · simp [productConj]
    · simp [productConj]
  have hG : (fun y : G => productConj φ h g (1, y)) =
      fun y : G => (h * φ (g * y * g⁻¹) h⁻¹, g * y * g⁻¹) := by
    funext y
    apply Prod.ext
    · simp [productConj]
    · rfl
  have he := mfderiv_prod_eq_add_apply (I := I) (I' := J) (I'' := I.prod J) (v := v) hd
  have he' :
      (show E × F from mfderiv (I.prod J) (I.prod J) (productConj φ h g) (1, 1) v) =
        (show E × F from mfderiv I (I.prod J)
          (fun x : H => productConj φ h g (x, 1)) 1 v.1) +
        (show E × F from mfderiv J (I.prod J)
          (fun y : G => productConj φ h g (1, y)) 1 v.2) := he
  rw [hH, hG] at he'
  exact he'
