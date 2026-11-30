import OMAStatements.S_mo_244456
import Mathlib

open Matrix Polynomial Set OMA.S_mo_244456

theorem OMA.solution : type_of% @OMA.S_mo_244456.main := by
  intro n m hm hmul
  let _ : MetricSpace (GL (Fin n) ℝ) := m
  let T := Icc (0 : ℝ) 1
  let t₀ : T := ⟨0, le_rfl, zero_le_one⟩
  let _ : Nonempty T := ⟨t₀⟩
  have heval (A : GL (Fin n) ℝ[X]) : Continuous fun t : ℝ => evaluate n t A := by
    apply Units.continuous_iff.mpr
    constructor
    · apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact ((A : Matrix (Fin n) (Fin n) ℝ[X]) i j).continuous
    · apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact (((A⁻¹ : GL (Fin n) ℝ[X]) : Matrix (Fin n) (Fin n) ℝ[X]) i j).continuous
  let D (A B : GL (Fin n) ℝ[X]) := ⨆ t : T, dist (evaluate n t A) (evaluate n t B)
  have bound (A B : GL (Fin n) ℝ[X]) :
      BddAbove (range fun t : T => dist (evaluate n t A) (evaluate n t B)) := by
    have hc := hm.comp ((heval A).prodMk (heval B))
    rw [← image_eq_range (fun t : ℝ => dist (evaluate n t A) (evaluate n t B)) T]
    exact (isCompact_Icc.image hc).bddAbove
  have sep (A B : GL (Fin n) ℝ[X]) (hh : D A B = 0) : A = B := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    apply eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono
    intro t ht
    let t' : T := ⟨t, Ioo_subset_Icc_self ht⟩
    have hd := le_ciSup (bound A B) t'
    rw [show (⨆ t : T, dist (evaluate n t A) (evaluate n t B)) = D A B from rfl, hh] at hd
    have heq := dist_eq_zero.mp (le_antisymm hd dist_nonneg)
    exact congrArg (fun U : GL (Fin n) ℝ => (U : Matrix (Fin n) (Fin n) ℝ) i j) heq
  let M : MetricSpace (GL (Fin n) ℝ[X]) :=
    { dist := D
      dist_self := fun _ => by simp [D]
      dist_comm := fun A B => by simp only [D, dist_comm]
      dist_triangle := fun A B C => by
        apply ciSup_le
        intro t
        exact (dist_triangle _ (evaluate n t B) _).trans
          (add_le_add (le_ciSup (bound A B) t) (le_ciSup (bound B C) t))
      eq_of_dist_eq_zero := sep _ _ }
  refine ⟨M, fun _ _ => rfl, ?_, ?_⟩
  · intro A B C
    change D (A * B) (A * C) = D B C
    simp only [D, map_mul, hmul]
  · intro A B
    have hconst (t : ℝ) (U : GL (Fin n) ℝ) : evaluate n t (constants n U) = U := by
      apply Units.ext
      ext i j
      exact eval_C
    change D (constants n A) (constants n B) = dist A B
    simp only [D, hconst, ciSup_const]
