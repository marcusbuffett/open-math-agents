import OMAStatements.S_mo_22689

open OMA.S_mo_22689
open scoped BigOperators

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_22689.main := by
  classical
  intro A X _ _ μ _ cost C hm hc
  let V := fun x => ⨅ j, cost j x
  have hB (x : X) : BddBelow (Set.range fun j => cost j x) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact (hc j x).1⟩
  have hV (x : X) : 0 ≤ V x ∧ V x ≤ C :=
    ⟨le_ciInf (fun j => (hc j x).1), (ciInf_le (hB x) 0).trans (hc 0 x).2⟩
  have hVm : Measurable V := Measurable.iInf hm
  have hsel (ε : ℝ) (hε : 0 < ε) : ∃ select : X → ℕ, Measurable select ∧
      ∀ x, cost (select x) x < V x + ε := by
    have hex (x : X) : ∃ j, cost j x < V x + ε :=
      exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)
    exact ⟨fun x => Nat.find (hex x),
      measurable_find hex (fun j => measurableSet_lt (hm j) (hVm.add_const _)),
      fun x => Nat.find_spec (hex x)⟩
  refine ⟨hsel, ?_⟩
  congr 1
  funext a
  let J := fun s : {f : X → ℕ // Measurable f} => ∫ x, cost (s.val x) x ∂μ a
  let : Nonempty {f : X → ℕ // Measurable f} := ⟨⟨fun _ => 0, measurable_const⟩⟩
  have hVi : Integrable V (μ a) :=
    Integrable.of_bound hVm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hV x).1]
        using (hV x).2)
  have hJ (s : {f : X → ℕ // Measurable f}) :
      Integrable (fun x => cost (s.val x) x) (μ a) := by
    have hmeas : Measurable (fun x => cost (s.val x) x) :=
      (measurable_from_prod_countable_left (f := fun p : X × ℕ => cost p.2 p.1) hm).comp
        (measurable_id.prodMk s.property)
    apply Integrable.of_bound hmeas.aestronglyMeasurable C
    exact Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hc _ _).1] using (hc (s.val x) x).2
  have hj0 : BddBelow (Set.range J) := ⟨0, by
    rintro _ ⟨s, rfl⟩
    exact integral_nonneg fun x => (hc (s.val x) x).1⟩
  apply le_antisymm
  · by_contra! hlt
    let ε := ((⨅ s, J s) - ∫ x, V x ∂μ a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨s, hsm, hs⟩ := hsel ε hε
    have hleft := ciInf_le hj0 ⟨s, hsm⟩
    have hright := integral_mono (hJ ⟨s, hsm⟩) (hVi.add (integrable_const ε))
      (fun x => (hs x).le)
    change J ⟨s, hsm⟩ ≤ ∫ x, V x + ε ∂μ a at hright
    rw [integral_add hVi (integrable_const ε), integral_const] at hright
    simp only [probReal_univ, one_smul] at hright
    dsimp [J] at hleft
    dsimp [ε] at hright
    linarith
  · exact le_ciInf fun s => integral_mono hVi (hJ s) (fun x => ciInf_le (hB x) _)
