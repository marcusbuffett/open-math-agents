import OMAStatements.S_mo_419004
import Mathlib

open Diffeology Set TopologicalSpace
open scoped Topology

private noncomputable abbrev tame : DiffeologicalSpace Bool :=
  .ofCorePlotsOn {
    isPlotOn := fun {_ u} _ p => ∀ b : Bool, IsLocallyClosed (u ∩ p ⁻¹' {b})
    isPlotOn_congr := by
      intro n u hu p q h
      have h_eq (b : Bool) : u ∩ p ⁻¹' {b} = u ∩ q ⁻¹' {b} := by
        ext x
        change (x ∈ u ∧ p x = b) ↔ (x ∈ u ∧ q x = b)
        constructor <;> rintro ⟨hx, he⟩ <;> exact ⟨hx, by simpa only [h hx] using he⟩
      simp_rw [h_eq]
    isPlot_const := by
      intro n b c
      by_cases h : b = c <;> simp [h, isOpen_univ.isLocallyClosed, isOpen_empty.isLocallyClosed]
    isPlotOn_reparam := by
      intro n m u v hu hv p f hmap hp hf b
      let g : v → _ := fun x => f x
      have hcont : Continuous g := continuousOn_iff_continuous_domRestrict.mp hf.continuousOn
      have heq : Subtype.val '' (g ⁻¹' (u ∩ p ⁻¹' {b})) = v ∩ (p ∘ f) ⁻¹' {b} := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.2, hy.2⟩
        · intro hx
          exact ⟨⟨x, hx.1⟩, ⟨hmap hx.1, hx.2⟩, rfl⟩
      rw [← heq]
      exact ((hp b).preimage hcont).image Topology.IsInducing.subtypeVal
        (by simpa using hv.isLocallyClosed)
    locality := by
      intro n u hu p h b
      let s := p ⁻¹' ({b} : Set Bool)
      apply ((isLocallyClosed_tfae (u ∩ s)).out 0 3).mpr
      rintro x ⟨hxu, hxs⟩
      obtain ⟨v, hv, hxv, hvp⟩ := h x hxu
      have hlocal : ∀ y ∈ v ∩ s, ∃ w, y ∈ w ∧ IsOpen w ∧ w ∩ closure (v ∩ s) ⊆ v ∩ s :=
        ((isLocallyClosed_tfae (v ∩ s)).out 0 3).mp (hvp b)
      obtain ⟨w, hxw, hw, hwsub⟩ := hlocal x ⟨hxv, hxs⟩
      refine ⟨u ∩ v ∩ w, ⟨⟨hxu, hxv⟩, hxw⟩, (hu.inter hv).inter hw, ?_⟩
      rintro y ⟨⟨⟨hyu, hyv⟩, hyw⟩, hcl⟩
      have hsmall : y ∈ closure (v ∩ s) :=
        (hv.inter_closure.trans (closure_mono (by
          rintro z ⟨hzv, _, hzs⟩
          exact ⟨hzv, hzs⟩))) ⟨hyv, hcl⟩
      exact ⟨hyu, (hwsub ⟨hyw, hsmall⟩).2⟩ }

theorem OMA.solution : type_of% @OMA.S_mo_419004.main := by
  classical
  let E := EuclideanSpace ℝ (Fin 1)
  let p (b : Bool) (x : E) : Bool := if x = 0 then b else !b
  have hplot (b : Bool) : @IsPlot Bool tame 1 (p b) := by
    change ∀ c : Bool, IsLocallyClosed (univ ∩ p b ⁻¹' {c})
    intro c
    rw [univ_inter]
    by_cases h : b = c
    · subst c
      have heq : p b ⁻¹' {b} = ({0} : Set E) := by
        ext x
        by_cases hx : x = 0 <;> cases b <;> simp [p, hx]
      rw [heq]
      exact isClosed_singleton.isLocallyClosed
    · have heq : p b ⁻¹' {c} = ({0} : Set E)ᶜ := by
        ext x
        by_cases hx : x = 0 <;> cases b <;> cases c <;> simp_all [p]
      rw [heq]
      exact isClosed_singleton.isOpen_compl.isLocallyClosed
  let coarse : DiffeologicalSpace Bool := DiffeologicalSpace.generateFrom univ
  have htopplot (p' : E → Bool) : @IsPlot Bool coarse 1 p' :=
    DiffeologicalSpace.isPlot_generatedFrom_of_mem (g := univ) (by exact mem_univ (⟨1, p'⟩ : (n : ℕ) × (EuclideanSpace ℝ (Fin n) → Bool)))
  have htopology (D : DiffeologicalSpace Bool) (hD : ∀ b, @IsPlot Bool D 1 (p b)) :
      D.dTopology = ⊤ := by
    ext u
    rw [TopologicalSpace.isOpen_top_iff]
    constructor
    · intro hu
      by_cases hf : false ∈ u <;> by_cases ht : true ∈ u
      · right
        ext b
        cases b <;> simp [hf, ht]
      · exfalso
        have heq : p false ⁻¹' u = ({0} : Set E) := by
          ext x
          by_cases hx : x = 0 <;> simp [p, hx, hf, ht]
        exact not_isOpen_singleton (0 : E) (heq ▸ D.isOpen_iff_preimages_plots.mp hu _ (hD false))
      · exfalso
        have heq : p true ⁻¹' u = ({0} : Set E) := by
          ext x
          by_cases hx : x = 0 <;> simp [p, hx, hf, ht]
        exact not_isOpen_singleton (0 : E) (heq ▸ D.isOpen_iff_preimages_plots.mp hu _ (hD true))
      · left
        ext b
        cases b <;> simp [hf, ht]
    · rintro (rfl | rfl)
      · exact @isOpen_empty Bool D.dTopology
      · exact @isOpen_univ Bool D.dTopology
  have hvals (D : DiffeologicalSpace Bool) (hD : D.dTopology = ⊤) (f : Bool → ℝ) :
      @DSmooth Bool ℝ D _ f ↔ f false = f true := by
    constructor
    · intro hf
      have hc := hf.continuous
      have hreal : @dTopology ℝ _ = (inferInstance : TopologicalSpace ℝ) :=
        IsDTopologyCompatible.dTop_eq ℝ
      change @Continuous Bool ℝ D.dTopology (@dTopology ℝ _) f at hc
      rw [hD, hreal] at hc
      by_contra hne
      have ho : @IsOpen Bool ⊤ (f ⁻¹' ({f false} : Set ℝ)ᶜ) :=
        @IsOpen.preimage Bool ℝ ⊤ _ f hc _ isClosed_singleton.isOpen_compl
      rcases (TopologicalSpace.isOpen_top_iff _).mp ho with h | h
      · have ht : true ∈ f ⁻¹' ({f false} : Set ℝ)ᶜ := by simpa using Ne.symm hne
        rw [h] at ht
        exact ht
      · have hf' : false ∈ f ⁻¹' ({f false} : Set ℝ)ᶜ := by rw [h]; trivial
        simp at hf'
    · intro he
      have heq : f = fun _ => f true := by
        funext b
        cases b <;> simp [he]
      rw [heq]
      exact dSmooth_const
  have h₁ := htopology coarse (fun b => htopplot (p b))
  have h₂ := htopology tame hplot
  refine ⟨coarse, tame, h₁, h₂, hvals coarse h₁, hvals tame h₂, ?_⟩
  intro hsmooth
  let z (x : E) : Bool := if Irrational (x 0) then true else false
  have hz : @IsPlot Bool tame 1 z := hsmooth 1 z (htopplot z)
  have hzfalse : IsLocallyClosed {x : E | ¬ Irrational (x 0)} := by
    have hp : IsLocallyClosed (univ ∩ z ⁻¹' {false}) := hz false
    rw [univ_inter] at hp
    have heq : z ⁻¹' {false} = {x : E | ¬ Irrational (x 0)} := by
      ext x
      by_cases hx : Irrational (x 0) <;> simp [z, hx]
    rwa [heq] at hp
  let i : ℝ → E := fun x => WithLp.toLp 2 (fun _ => x)
  have hi : Continuous i := (PiLp.continuous_toLp _ _).comp (continuous_pi fun _ => continuous_id)
  have hrat : IsLocallyClosed {x : ℝ | ¬ Irrational x} := by
    convert hzfalse.preimage hi using 1
    ext x
    simp [i]
  have hr : Dense {x : ℝ | ¬ Irrational x} := by
    rw [show {x : ℝ | ¬ Irrational x} = range ((↑) : ℚ → ℝ) by
      ext x
      simp [Irrational]]
    exact Rat.denseRange_cast
  obtain ⟨u, z, hu, hz, heq⟩ := hrat
  have hzu : z = univ :=
    eq_univ_of_univ_subset (hr.closure_eq ▸ closure_minimal (heq ▸ inter_subset_right) hz)
  rw [hzu, inter_univ] at heq
  have he : (closure {x : ℝ | Irrational x} ∩ u).Nonempty := by
    rw [dense_irrational.closure_eq, univ_inter, ← heq]
    exact ⟨0, by simp⟩
  have huempty := (closure_inter_open_nonempty_iff hu).mp he
  obtain ⟨x, hxirr, hxu⟩ := huempty
  have hxr : x ∈ {t : ℝ | ¬ Irrational t} := heq.symm ▸ hxu
  exact hxr hxirr
