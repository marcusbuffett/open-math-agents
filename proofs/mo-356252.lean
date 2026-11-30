import OMAStatements.S_mo_356252
import Mathlib

open OMA.S_mo_356252

open Set Filter ContinuousMap
open scoped unitInterval Topology

private theorem singletonObstruction {X : Type} [TopologicalSpace X] (p : X)
    (hp : ConeAlgebra p) (y : X) (hy : IsOpen ({y} : Set X))
    (U : Set X) (hU : IsOpen U) (hpU : p ∈ U) : y ∈ U := by
  obtain ⟨h, h₀, h₁, hM⟩ := hp
  have hc : Continuous (fun t : I => h (t, y)) :=
    h.continuous.comp (continuous_id.prodMk continuous_const)
  have hpre : (fun t : I => h (t, y)) ⁻¹' {y} ∈ 𝓝 (1 : I) :=
    hc.continuousAt.preimage_mem_nhds (by simpa [h₁] using hy.mem_nhds (mem_singleton y))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have hδone : δ ≤ 1 := le_trans (min_le_right ..) (by norm_num)
  let t : I := ⟨1 - δ, by constructor <;> linarith⟩
  have htball : t ∈ Metric.ball (1 : I) ε := by
    change |1 - δ - 1| < ε
    simpa [show 1 - δ - 1 = -δ by ring, abs_of_nonneg hδ.le] using hδε
  have hfix : h (t, y) = y := hball htball
  have hfixpow (n : ℕ) : h (t ^ n, y) = y := by
    induction n with
    | zero => simpa only [pow_zero] using h₁ y
    | succ n ih => rw [pow_succ, ← hM, hfix, ih]
  have htend : Tendsto (fun n : ℕ => t ^ n) atTop (𝓝 (0 : I)) := by
    apply tendsto_subtype_rng.mpr
    have hcoe (n : ℕ) : ((t ^ n : I) : ℝ) = (t : ℝ) ^ n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, pow_succ]
        change ((t ^ n : I) : ℝ) * (t : ℝ) = _
        rw [ih]
    change Tendsto (fun n : ℕ => ((t ^ n : I) : ℝ)) atTop (𝓝 (0 : ℝ))
    simpa only [hcoe] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ t from t.property.1)
        (show (t : ℝ) < 1 from sub_lt_self _ hδ))
  have htarget : Tendsto (fun n : ℕ => h (t ^ n, y)) atTop (𝓝 p) := by
    rw [← h₀ y]
    exact hc.continuousAt.tendsto.comp htend
  have he : ∀ᶠ n : ℕ in atTop, h (t ^ n, y) ∈ U := htarget.eventually (hU.mem_nhds hpU)
  obtain ⟨n, hn⟩ := he.exists
  simpa only [hfixpow] using hn

private def upper {f : Fence → Fence}
    (hf : ∀ x y, Above x y → Above (f x) (f y)) : C(Fence, Fence) :=
  ⟨f, by
    rw [continuous_def]
    intro U hU x y hxy hx
    exact hU (hf x y hxy) hx⟩

private theorem comparable (f g : C(Fence, Fence))
    (h : ∀ x, Above (f x) (g x)) : f.Homotopic g := by
  classical
  let lift (q : I × Fence) := if q.1 = 0 then f q.2 else g q.2
  have hl : Continuous lift := by
    rw [continuous_def]
    intro U hU
    have he : lift ⁻¹' U =
        (univ : Set I) ×ˢ (f ⁻¹' U) ∪ ({0} : Set I)ᶜ ×ˢ (g ⁻¹' U) := by
      ext q
      by_cases hq : q.1 = 0 <;> simp [lift, hq]
      intro hf
      exact hU (h q.2) hf
    rw [he]
    exact (isOpen_univ.prod (hU.preimage f.continuous)).union
      (isOpen_compl_singleton.prod (hU.preimage g.continuous))
  exact ⟨⟨⟨lift, hl⟩, by simp [lift], by simp [lift]⟩⟩

private def stepA (x : Fence) : Fence := if x = 0 then 1 else x
private def stepB (x : Fence) : Fence := if x = 0 ∨ x = 1 then 2 else x
private def stepC (x : Fence) : Fence := if x = 3 ∨ x = 4 then 3 else stepB x

theorem OMA.solution : type_of% @OMA.S_mo_356252.main := by
  refine ⟨fun p hp => singletonObstruction p hp, ?_, ?_⟩
  · apply (contractible_iff_id_nullhomotopic Fence).mpr
    refine ⟨2, ?_⟩
    let a := upper (f := stepA) (by decide)
    let b := upper (f := stepB) (by decide)
    let c := upper (f := stepC) (by decide)
    have ha : a.Homotopic (ContinuousMap.id Fence) :=
      comparable _ _ (show ∀ x, Above (stepA x) x from by decide)
    have hab : a.Homotopic b :=
      comparable _ _ (show ∀ x, Above (stepA x) (stepB x) from by decide)
    have hcb : c.Homotopic b :=
      comparable _ _ (show ∀ x, Above (stepC x) (stepB x) from by decide)
    have hc : c.Homotopic (ContinuousMap.const Fence 2) :=
      comparable _ _ (show ∀ x, Above (stepC x) 2 from by decide)
    exact ha.symm.trans (hab.trans (hcb.symm.trans hc))
  · rintro ⟨p, hp⟩
    let U : Set Fence := {z | Above p z}
    have htrans : ∀ x y z, Above x y → Above y z → Above x z := by decide
    have hU : IsOpen U := fun _ _ hxy hx => htrans _ _ _ hx hxy
    have hpU : p ∈ U := Or.inl rfl
    have openMax : ∀ m : Fence, m = 0 ∨ m = 2 ∨ m = 4 →
        ∀ x y : Fence, Above x y → x = m → y = m := by decide
    have hm (m : Fence) (hm : m = 0 ∨ m = 2 ∨ m = 4) : Above p m :=
      singletonObstruction p hp m (fun _ _ hxy hx => openMax m hm _ _ hxy hx) U hU hpU
    have hbad : ∀ x : Fence, ¬(Above x 0 ∧ Above x 2 ∧ Above x 4) := by decide
    exact hbad p ⟨hm 0 (by decide), hm 2 (by decide), hm 4 (by decide)⟩
