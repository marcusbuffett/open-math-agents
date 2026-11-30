import OMAStatements.S_mo_416360
import Mathlib

open OMA.S_mo_416360

private theorem hullInsideStrictSublevel {n : ℕ} {L : Set (Point n)} (hL : IsCompact L)
    {p : MvPolynomial (Fin n) ℂ} {r : ℝ}
    (h : ∀ x ∈ L, ‖MvPolynomial.eval x p‖ < r) {z : Point n} (hz : z ∈ hull L) :
    ‖MvPolynomial.eval z p‖ < r := by
  by_cases hne : L.Nonempty
  · obtain ⟨w, hw, hmax⟩ := hL.exists_isMaxOn hne p.continuous_eval.norm.continuousOn
    exact (hz p _ hmax).trans_lt (h w hw)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne] at hz
    have hh := hz 0 (-1) (by simp)
    norm_num at hh

theorem OMA.solution : type_of% @OMA.S_mo_416360.main := by
  classical
  intro n K hK
  constructor
  · intro hconv V hV hKV
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
    let R : ℝ := max R₀ 0 + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hKR (x : Point n) (hx : x ∈ K) (i : Fin n) : ‖x i‖ < R :=
      (((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i).trans ((hR₀ x hx).trans (le_max_left _ _))).trans_lt
        (lt_add_one _)
    let B := Metric.closedBall (0 : Point n) R
    let S := B \ V
    have hS : IsCompact S := (isCompact_closedBall _ _).diff hV
    have separate (z : S) :
        ∃ (p : MvPolynomial (Fin n) ℂ) (r : ℝ),
          (∀ x ∈ K, ‖MvPolynomial.eval x p‖ ≤ r) ∧ r < ‖MvPolynomial.eval z.val p‖ := by
      have hn : (z : Point n) ∉ hull K := fun hz => z.property.2 (hKV (hconv ▸ hz))
      change ¬ (∀ (p : MvPolynomial (Fin n) ℂ) (r : ℝ),
        (∀ x ∈ K, ‖MvPolynomial.eval x p‖ ≤ r) → ‖MvPolynomial.eval z.val p‖ ≤ r) at hn
      push Not at hn
      exact hn
    choose p r hpr hsep using separate
    let t (z : S) := (r z + ‖MvPolynomial.eval z.val (p z)‖) / 2
    let W (z : S) : Set (Point n) := {x | t z < ‖MvPolynomial.eval x (p z)‖}
    have hWo (z : S) : IsOpen (W z) := isOpen_lt continuous_const (p z).continuous_eval.norm
    have hSW : S ⊆ ⋃ z, W z := by
      intro x hx
      refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
      change t ⟨x, hx⟩ < ‖MvPolynomial.eval x (p ⟨x, hx⟩)‖
      dsimp [t]
      linarith [hsep ⟨x, hx⟩]
    obtain ⟨J, hJ⟩ := hS.elim_finite_subcover W hWo hSW
    let U : Set (Point n) :=
      (⋂ i : Fin n, {x | ‖x i‖ < R}) ∩
        (⋂ z ∈ J, {x | ‖MvPolynomial.eval x (p z)‖ < t z})
    have memU (x : Point n) : x ∈ U ↔ (∀ i, ‖x i‖ < R) ∧
        ∀ z ∈ J, ‖MvPolynomial.eval x (p z)‖ < t z := by
      simp [U]
    refine ⟨U, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const).inter
        (isOpen_biInter_finset fun z _ => isOpen_lt (p z).continuous_eval.norm continuous_const)
    · intro L hLU hL x hx
      apply (memU x).mpr
      constructor
      · intro i
        simpa using hullInsideStrictSublevel hL (p := MvPolynomial.X i)
          (fun y hy => by simpa using ((memU y).mp (hLU hy)).1 i) hx
      · intro z hz
        exact hullInsideStrictSublevel hL (fun y hy => ((memU y).mp (hLU hy)).2 z hz) hx
    · intro x hx
      refine (memU x).mpr ⟨hKR x hx, fun z _ => ?_⟩
      dsimp [t]
      linarith [hpr z x hx, hsep z]
    · intro x hx
      by_contra hxV
      have hxu := (memU x).mp hx
      have hxB : x ∈ B := by
        rw [show B = Metric.closedBall (0 : Point n) R from rfl, Metric.mem_closedBall,
          dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
        exact fun i => (hxu.1 i).le
      have hxJ := hJ (show x ∈ S from ⟨hxB, hxV⟩)
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hxJ
      obtain ⟨hj, hzw⟩ := Set.mem_iUnion.mp hz
      exact (not_lt_of_ge (hxu.2 z hj).le) hzw
  · intro hb
    apply Set.Subset.antisymm _ (fun x hx p r hr => hr x hx)
    intro x hx
    by_contra hnot
    obtain ⟨U, hU, hKU, hUV⟩ := hb ({x} : Set (Point n))ᶜ isClosed_singleton.isOpen_compl
      (fun y hy he => hnot (Set.mem_singleton_iff.mp he ▸ hy))
    exact hUV (hU.2 K hKU hK hx) (Set.mem_singleton x)
