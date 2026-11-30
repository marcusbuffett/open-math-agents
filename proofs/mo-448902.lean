import OMAStatements.S_mo_448902
import Mathlib

open OMA.S_mo_448902

universe u

private theorem normBound {K : Type u} [NormedField K] {D : Set K} {f : K → K}
    (hf : krasnerAnalytic D f) : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ D, ‖f x‖ ≤ M := by
  obtain ⟨p, q, _, ⟨C, hC⟩, h⟩ := hf 1 one_pos
  refine ⟨max 1 (1 + C), le_max_left _ _, fun x hx => ?_⟩
  calc
    ‖f x‖ = ‖(f x - p.eval x / q.eval x) + p.eval x / q.eval x‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖f x - p.eval x / q.eval x‖ + ‖p.eval x / q.eval x‖ := norm_add_le _ _
    _ ≤ 1 + C := add_le_add (h x hx).le (hC x hx)
    _ ≤ _ := le_max_right _ _

private theorem mul_analytic {K : Type u} [NormedField K] {D : Set K} {f g : K → K}
    (hf : krasnerAnalytic D f) (hg : krasnerAnalytic D g) :
    krasnerAnalytic D (fun x => f x * g x) := by
  obtain ⟨F, hF, hfF⟩ := normBound hf
  obtain ⟨G, hG, hgG⟩ := normBound hg
  intro ε hε
  let δ := min 1 (ε / (F + 1 + G))
  have hden : 0 < F + 1 + G := by linarith
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hden)
  have hδε : δ * (F + 1 + G) ≤ ε := (le_div_iff₀ hden).mp (min_le_right _ _)
  obtain ⟨p, q, hq, ⟨C, hC⟩, h₁⟩ := hf δ hδ
  obtain ⟨r, s, hs, ⟨E, hE⟩, h₂⟩ := hg δ hδ
  refine ⟨p * r, q * s, fun x hx => by simpa using mul_ne_zero (hq x hx) (hs x hx),
    ⟨max 0 C * max 0 E, fun x hx => ?_⟩, fun x hx => ?_⟩
  · simp only [Polynomial.eval_mul, mul_div_mul_comm, norm_mul]
    exact mul_le_mul (le_trans (hC x hx) (le_max_right _ _))
      (le_trans (hE x hx) (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)
  · rw [Polynomial.eval_mul, Polynomial.eval_mul, mul_div_mul_comm]
    let a := p.eval x / q.eval x
    let b := r.eval x / s.eval x
    change ‖f x * g x - a * b‖ < ε
    have ha : ‖a‖ ≤ F + 1 := by
      calc
        ‖a‖ = ‖f x + -(f x - a)‖ := by congr 1; ring
        _ ≤ ‖f x‖ + ‖f x - a‖ := by simpa only [norm_neg] using norm_add_le (f x) (-(f x - a))
        _ ≤ F + 1 := add_le_add (hfF x hx) ((h₁ x hx).le.trans (min_le_left _ _))
    calc
      ‖f x * g x - a * b‖ = ‖(f x - a) * g x + a * (g x - b)‖ := by congr 1; ring
      _ ≤ ‖f x - a‖ * ‖g x‖ + ‖a‖ * ‖g x - b‖ := by
        simpa only [norm_mul] using norm_add_le ((f x - a) * g x) (a * (g x - b))
      _ ≤ ‖f x - a‖ * G + (F + 1) * ‖g x - b‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hgG x hx) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      _ < δ * G + (F + 1) * δ :=
        add_lt_add (mul_lt_mul_of_pos_right (h₁ x hx) (by linarith))
          (mul_lt_mul_of_pos_left (h₂ x hx) (by linarith))
      _ = δ * (F + 1 + G) := by ring
      _ ≤ ε := hδε

theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n hn hf
  clear hn
  induction n with
  | zero =>
    intro ε hε
    refine ⟨1, 1, by simp, ⟨1, by simp⟩, ?_⟩
    intro x hx
    simpa using hε
  | succ n ih =>
    simpa only [pow_succ] using mul_analytic ih hf
