import OMAStatements.S_mo_488197
import Mathlib

open OMA.S_mo_488197

open Set Filter Topology

private theorem clopenFiber {X : Type*} [TopologicalSpace X] {g : X → Bool}
    (h : Continuous g) : IsClopen (g ⁻¹' {true}) :=
  ⟨isClosed_singleton.preimage h, (isOpen_discrete _).preimage h⟩

private theorem trueFiber_injective {X : Type*} {g h : X → Bool}
    (he : g ⁻¹' {true} = h ⁻¹' {true}) : g = h := by
  funext x
  have hx : g x = true ↔ h x = true := by
    change x ∈ g ⁻¹' {true} ↔ x ∈ h ⁻¹' {true}
    rw [he]
  cases hg : g x <;> cases hh : h x <;> simp_all

private theorem countableCompactSubspace {X : Type*} (C : Set (X → Bool))
    (hC : IsClosed C) [Countable C] : SecondCountableTopology C := by
  classical
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  have sep (g h : C) (hne : g ≠ h) : ∃ x : X, g.1 x ≠ h.1 x := by
    by_contra! u
    exact hne (Subtype.ext (funext u))
  let I := {p : C × C // p.1 ≠ p.2}
  let coord (p : I) := Classical.choose (sep p.1.1 p.1.2 p.2)
  let enc (g : C) (p : I) := g.1 (coord p)
  have hc : Continuous enc :=
    continuous_pi fun p => (continuous_apply (coord p)).comp continuous_subtype_val
  have hi : Function.Injective enc := by
    intro g h he
    by_contra hn
    exact (Classical.choose_spec (sep g h hn)) (congrFun he ⟨(g, h), hn⟩)
  exact ((hc.isClosedEmbedding hi).isEmbedding.isInducing).secondCountableTopology

private theorem countable_of_dlc (Y : Set (ℕ → Bool)) (hY : DoubleLimitContinuous Y) :
    Y.Countable := by
  classical
  let K := closure Y
  let D : Set K := Subtype.val ⁻¹' Y
  have hD : closure D = univ := by
    apply Set.eq_univ_of_forall
    intro y
    rw [closure_subtype]
    have hIm : Subtype.val '' D = Y := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hz
        exact ⟨⟨z, subset_closure hz⟩, hz, rfl⟩
    rw [hIm]
    exact y.2
  let row (n : ℕ) (y : K) : Bool := y.1 n
  let C := closure (range row)
  let : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have finiteMatch {g : K → Bool} (hg : g ∈ C) (ys : Finset K) :
      ∃ n, ∀ y ∈ ys, row n y = g y := by
    let U := ⋂ y ∈ ys, {f : K → Bool | f y ∈ ({g y} : Set Bool)}
    have hU : IsOpen U := isOpen_biInter_finset fun y _ =>
      (isOpen_discrete _).preimage (continuous_apply y)
    have hgU : g ∈ U := by simp [U]
    obtain ⟨_, hu, ⟨n, rfl⟩⟩ := mem_closure_iff_nhds.mp hg U (hU.mem_nhds hgU)
    simpa [U] using (show ∃ n, row n ∈ U from ⟨n, hu⟩)
  have hContinuous (g : K → Bool) (hg : g ∈ C) : Continuous g := by
    let Dfiber (b : Bool) : Set K := {y | g y = b} ∩ D
    have hclosure (b : Bool) : closure (Dfiber b) ⊆ {y | g y = b} := by
      intro y hy
      by_contra hne
      obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp hy
      let finiteTest (m : ℕ) : Finset K := insert y ((Finset.range (m + 1)).image z)
      choose x hx using fun m => finiteMatch hg (finiteTest m)
      have hrow (m : ℕ) : ∀ᶠ n in atTop, (z n).1 (x m) = g y := by
        have hl : Tendsto (fun n => (z n).1 (x m)) atTop (𝓝 (y.1 (x m))) :=
          (((continuous_apply (x m)).comp continuous_subtype_val).tendsto y).comp hlim
        have he : ∀ᶠ n in atTop, (z n).1 (x m) ∈ ({y.1 (x m)} : Set Bool) :=
          hl ((isOpen_discrete _).mem_nhds (mem_singleton _))
        filter_upwards [he] with n hn
        exact (mem_singleton_iff.mp hn).trans (hx m y (Finset.mem_insert_self _ _))
      have hcol (n : ℕ) : ∀ᶠ m in atTop, (z n).1 (x m) = b := by
        rw [eventually_atTop]
        refine ⟨n, fun m hnm => ?_⟩
        have hmem : z n ∈ finiteTest m := Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnm), rfl⟩)
        exact (hx m _ hmem).trans (hz n).1
      exact hne (hY x (fun n => (z n).1) (fun _ => g y) (fun _ => b) (g y) b
        (fun n => (hz n).2) hrow hcol (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl))
    have hcover : closure (Dfiber false) ∪ closure (Dfiber true) = univ := by
      have hUnion : Dfiber false ∪ Dfiber true = D := by
        ext z
        cases he : g z <;> simp [Dfiber, he]
      rw [← closure_union, hUnion, hD]
    have hclosed (b : Bool) : IsClosed (g ⁻¹' {b}) := by
      suffices he : g ⁻¹' ({b} : Set Bool) = closure (Dfiber b) from he ▸ isClosed_closure
      apply Set.Subset.antisymm _ (hclosure b)
      intro y hy
      have hy' : g y = b := mem_singleton_iff.mp hy
      have hm : y ∈ closure (Dfiber false) ∪ closure (Dfiber true) :=
        hcover.symm ▸ mem_univ y
      cases b
      · exact hm.elim id (fun h => by have := hclosure true h; simp_all)
      · exact hm.elim (fun h => by have := hclosure false h; simp_all) id
    rw [continuous_iff_continuousAt]
    intro y
    have hopen : IsOpen (g ⁻¹' ({g y} : Set Bool)) := by
      have he : g ⁻¹' ({g y} : Set Bool) = (g ⁻¹' ({!(g y)} : Set Bool))ᶜ := by
        ext z
        cases g y <;> cases hz : g z <;> simp [hz]
      rw [he]
      exact (hclosed _).isOpen_compl
    intro u hu
    have hmem : g y ∈ u := mem_of_mem_nhds hu
    change g ⁻¹' u ∈ 𝓝 y
    exact mem_of_superset (hopen.mem_nhds (mem_singleton _)) fun z hz =>
      by simpa [show g z = g y from mem_singleton_iff.mp hz] using hmem
  have : Countable (TopologicalSpace.Clopens K) :=
    (TopologicalSpace.Clopens.countable_iff_secondCountable (X := K)).mpr inferInstance
  let codeC (g : C) : TopologicalSpace.Clopens K :=
    ⟨g.1 ⁻¹' {true}, clopenFiber (hContinuous g.1 g.2)⟩
  have : Countable C := Function.Injective.countable (f := codeC) fun g h he =>
    Subtype.ext (trueFiber_injective (congrArg (fun s : TopologicalSpace.Clopens K => (s : Set K)) he))
  let : CompactSpace C := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let : SecondCountableTopology C := countableCompactSubspace C isClosed_closure
  have : Countable (TopologicalSpace.Clopens C) :=
    (TopologicalSpace.Clopens.countable_iff_secondCountable (X := C)).mpr inferInstance
  let codeK (y : K) : TopologicalSpace.Clopens C :=
    ⟨(fun g : C => g.1 y) ⁻¹' {true},
      clopenFiber ((continuous_apply y).comp continuous_subtype_val)⟩
  have hinj : Function.Injective codeK := by
    intro y z he
    have hfun := trueFiber_injective
      (congrArg (fun s : TopologicalSpace.Clopens C => (s : Set C)) he)
    exact Subtype.ext (funext fun n => congrFun hfun ⟨row n, subset_closure ⟨n, rfl⟩⟩)
  have : Countable K := hinj.countable
  exact (Set.to_countable K).mono subset_closure

theorem OMA.solution : type_of% @OMA.S_mo_488197.main := by
  refine ⟨countable_of_dlc, ?_⟩
  rintro ⟨Y, hp, hn, hd⟩
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (ℕ → Bool)
  obtain ⟨f, hsub, _, hinj⟩ := hp.exists_nat_bool_injection hn
  have : Countable Y := (countable_of_dlc Y hd).to_subtype
  have hcount : Countable (ℕ → Bool) :=
    Function.Injective.countable (f := fun a => (⟨f a, hsub ⟨a, rfl⟩⟩ : Y))
      (fun a b h => hinj (congrArg Subtype.val h))
  let := hcount
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := he (fun i => !(e i i))
  have hc := congrFun hn n
  cases hn' : e n n <;> simp_all
