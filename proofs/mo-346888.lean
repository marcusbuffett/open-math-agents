import OMAStatements.S_mo_346888
import Mathlib

open Filter Set TopologicalSpace OMA.S_mo_346888

theorem OMA.solution : type_of% @OMA.S_mo_346888.main := by
  classical
  intro A _
  constructor
  · rintro h ⟨s, hs⟩
    let f (n : ℕ) (a : A) : ℝ := if n ∈ s a then 0 else 1
    have hb (a : A) : TotallyBounded (range fun n => f n a) := by
      refine ((finite_singleton (1 : ℝ)).insert 0).totallyBounded.subset ?_
      rintro _ ⟨n, rfl⟩
      by_cases hn : n ∈ s a <;> simp [f, hn]
    obtain ⟨σ, g, hσ, hg⟩ := h ℝ f hb
    obtain ⟨a, h₀, h₁⟩ := hs σ hσ
    have hzero : g a = 0 := tendsto_nhds_unique_of_frequently_eq (hg a)
      tendsto_const_nhds (h₀.mono fun n hn => by simp [f, hn])
    have hone : g a = 1 := tendsto_nhds_unique_of_frequently_eq (hg a)
      tendsto_const_nhds (h₁.mono fun n hn => by simp [f, hn])
    exact zero_ne_one (hzero.symm.trans hone)
  · intro h X _ _ _ f hb
    have hcard : Cardinal.mk (A × ℕ) = Cardinal.mk A := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat,
        Cardinal.mul_eq_max (Cardinal.aleph0_le_mk A) le_rfl,
        max_eq_left (Cardinal.aleph0_le_mk A)]
    let e := (Cardinal.eq.mp hcard).some
    obtain ⟨b, henum⟩ := countable_iff_exists_subset_range.mp (countable_countableBasis X)
    let s (a : A) : Set ℕ := {n | f n (e.symm a).1 ∈ b (e.symm a).2}
    have hns : ¬ IsSplittingFamily s := fun hs => h ⟨s, hs⟩
    simp only [IsSplittingFamily, not_forall] at hns
    obtain ⟨σ, hσ, hn⟩ := hns
    have hpoint (a : A) : ∃ x, Tendsto (fun n => f (σ n) a) atTop (nhds x) := by
      have hcompact := (hb a).closure.isCompact_of_isClosed isClosed_closure
      obtain ⟨x, _, τ, hτ, hlim⟩ :=
        hcompact.isSeqCompact (x := fun n => f (σ n) a) (fun n => subset_closure ⟨σ n, rfl⟩)
      refine ⟨x, (isBasis_countableBasis X).nhds_hasBasis.tendsto_right_iff.mpr ?_⟩
      intro u hu
      obtain ⟨j, rfl⟩ := henum hu.1
      have hf : ∃ᶠ n in atTop, f (σ n) a ∈ b j := by
        have hmem := hlim.eventually ((isBasis_countableBasis X).isOpen hu.1 |>.mem_nhds hu.2)
        by_contra hnf
        have hnot : ∀ᶠ n in atTop, f (σ n) a ∉ b j := not_frequently.mp hnf
        have hb' := hτ.tendsto_atTop.eventually hnot
        exact ((hmem.and hb').exists.elim fun _ hn' => hn'.2 hn'.1)
      by_contra hne
      have hfn : ∃ᶠ n in atTop, f (σ n) a ∉ b j := by
        rw [Filter.Frequently]
        simpa only [not_not] using hne
      exact hn ⟨e (a, j), by simpa [s] using And.intro hf hfn⟩
    choose g hg using hpoint
    exact ⟨σ, g, hσ, hg⟩
