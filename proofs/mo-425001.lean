import OMAStatements.S_mo_425001
import Mathlib

open Metric Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_425001.main := by
  classical
  intro h
  obtain ⟨m, c₁, c₂, Q, hc₁, _, hm, hQ⟩ :=
    h (ball (0 : ℂ) 2) (closedBall 0 1) 1 isOpen_ball isBounded_ball
      ((convex_ball (0 : ℂ) 2).isConnected ⟨0, mem_ball_self (by norm_num)⟩)
      (isCompact_closedBall _ _) (closedBall_subset_ball (by norm_num)) (by omega)
      (fun w ↦ Complex.sin (w.1 * w.2 0)) (by
        intro w _
        have hfst := (ContinuousLinearMap.fst ℂ ℂ (Fin 1 → ℂ)).analyticAt (x := w)
        have hsnd := (ContinuousLinearMap.snd ℂ ℂ (Fin 1 → ℂ)).analyticAt (x := w)
        have heval := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt
          (x := w.2)
        exact Complex.analyticAt_sin.comp (hfst.mul (heval.comp hsnd)))
  let N : ℕ := m + 2
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let p : Fin 1 → ℂ := fun _ ↦ (N : ℂ) * Real.pi
  let x : Fin (m + 1) → ℂ := fun i ↦ (i.val : ℂ) / N
  have hmem (r : ℝ) (hr : 0 ≤ r) (hNr : r ≤ N) :
      (↑(r / N) : ℂ) ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr hN.le)]
    exact (div_le_one hN).2 hNr
  have hx (i : Fin (m + 1)) : x i ∈ closedBall 0 1 := by
    simpa [x] using hmem (i.val : ℝ) (Nat.cast_nonneg _) (by
      exact_mod_cast (show i.val ≤ N by dsimp [N]; omega))
  have hroot (i : Fin (m + 1)) : (Q p).eval (x i) = 0 := by
    have he : x i * p 0 = (i.val : ℂ) * Real.pi := by
      dsimp [x, p]
      field_simp
    have heval := (hQ (x i) (hx i) p).1
    rw [he, Complex.sin_nat_mul_pi, norm_zero] at heval
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right heval hc₁) (norm_nonneg _))
  let z : ℂ := ↑((1 / 2 : ℝ) / N)
  have hz : z ∈ closedBall 0 1 := hmem _ (by norm_num) (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by dsimp [N]; omega)
    linarith)
  have hval : z * p 0 = (Real.pi : ℂ) / 2 := by
    dsimp [z, p]
    push_cast
    field_simp
  have hne : Q p ≠ 0 := by
    intro hp
    have hh := (hQ z hz p).2
    simp [hp, hval, Complex.sin_pi_div_two] at hh
    norm_num at hh
  have hinj : Function.Injective x := by
    intro i j hij
    apply Fin.ext
    have hc : (i.val : ℂ) = (j.val : ℂ) := (div_left_inj' hNC).mp hij
    exact_mod_cast hc
  let roots := Finset.univ.map ⟨x, hinj⟩
  have hsub : roots.val ⊆ (Q p).roots := by
    intro y hy
    have hy' : y ∈ roots := hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy'
    exact (mem_roots hne).2 (hroot i)
  have hle := (card_le_degree_of_subset_roots hsub).trans (hm p)
  simp [roots] at hle
