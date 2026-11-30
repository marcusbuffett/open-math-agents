import OMAStatements.S_mo_136511
import Mathlib

open MeasureTheory Set OMA.S_mo_136511
open scoped ENNReal

private theorem partitionMono {n : ℕ} (u : Partition n) : Monotone (atIndex u) :=
  u.2.comp Fin.clamp_monotone

private theorem variation_partition {X : Type} [MetricSpace X] (f : Time → X)
    {n : ℕ} (u : Partition n) :
    eVariationOn f (atIndex u '' Iic n) =
      partitionSum (fun a b ↦ edist (f a) (f b)) n u := by
  simpa only [partitionSum, edist_comm] using
    eVariationOn.image_range_of_monotone f (partitionMono u) n

private theorem variation_eq_sup {X : Type} [MetricSpace X] (f : Time → X) :
    eVariationOn f univ =
      ⨆ (n : ℕ) (u : Partition n), partitionSum (fun a b ↦ edist (f a) (f b)) n u := by
  refine le_antisymm ?_ (iSup_le fun n ↦ iSup_le fun u ↦
    eVariationOn.sum_le (partitionMono u) fun _ ↦ trivial)
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, u, hu, _⟩
  let p : Partition n := ⟨fun i ↦ u i, fun i j hij ↦ hu hij⟩
  refine le_iSup_of_le n (le_iSup_of_le p (le_of_eq ?_))
  unfold partitionSum
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp [atIndex, p, Fin.clamp, min_eq_left (show i ≤ n by omega),
    min_eq_left (show i + 1 ≤ n by omega)]

private theorem enumerate (s : Finset Time) (hs : s.Nonempty) :
    ∃ (n : ℕ) (u : Partition n), atIndex u '' Iic n = (s : Set Time) := by
  have hcard := Finset.card_pos.mpr hs
  let n := s.card - 1
  have h : s.card = n + 1 := by omega
  let e := s.orderEmbOfFin h
  let u : Partition n := ⟨e, e.monotone⟩
  refine ⟨n, u, ?_⟩
  rw [← s.range_orderEmbOfFin h]
  ext t
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨Fin.clamp i n, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i, by exact Nat.le_of_lt_succ i.isLt, ?_⟩
    simp [atIndex, u, e, Fin.clamp, min_eq_left (Nat.le_of_lt_succ i.isLt)]

private theorem continuous_partition {X : Type} [MetricSpace X] {f : Time → X}
    (hf : Continuous f) (n : ℕ) :
    Continuous (fun u : Partition n ↦ partitionSum (fun a b ↦ edist (f a) (f b)) n u) := by
  unfold partitionSum atIndex
  exact continuous_finsetSum _ fun i _ ↦
    (hf.comp ((continuous_apply (Fin.clamp (i + 1) n)).comp continuous_subtype_val)).edist
      (hf.comp ((continuous_apply (Fin.clamp i n)).comp continuous_subtype_val))

theorem OMA.solution : type_of% @OMA.S_mo_136511.main := by
  classical
  intro G X _ _ _ _ μ T γ hT hγ
  let f : G → Time → X := fun g t ↦ T g (γ t)
  have hfg (t : Time) : Continuous (fun g ↦ f g t) :=
    hT.comp (continuous_id.prodMk continuous_const)
  choose sample hcount hdense using fun n : ℕ ↦ TopologicalSpace.exists_countable_dense (Partition n)
  let _ (n : ℕ) : Countable (sample n) := (hcount n).to_subtype
  let nodes : Set Time := ⋃ p : Σ n, sample n, range p.2.1.1
  have hnodes : nodes.Countable := countable_iUnion fun _ ↦ countable_range _
  let _ : Countable nodes := hnodes.to_subtype
  let vertices (s : Finset nodes) : Finset Time := s.image Subtype.val
  let L (s : Finset nodes) (g : G) := eVariationOn (f g) (vertices s : Set Time)
  have hmono : Monotone L := by
    intro s t h g
    exact eVariationOn.mono _ (Finset.coe_subset.mpr (Finset.image_subset_image h))
  have hm (s : Finset nodes) : Measurable (L s) := by
    obtain h | h := (vertices s).eq_empty_or_nonempty
    · simp [L, h]
    · obtain ⟨n, u, hu⟩ := enumerate (vertices s) h
      simp only [L, ← hu, variation_partition, partitionSum]
      exact Finset.measurable_sum _ fun i _ ↦
        ((hfg (atIndex u (i + 1))).edist (hfg (atIndex u i))).measurable
  have hcover (n : ℕ) (u : sample n) :
      ∃ s : Finset nodes, atIndex u.1 '' Iic n ⊆ vertices s := by
    let a (i : Fin (n + 1)) : nodes :=
      ⟨u.1.1 i, mem_iUnion.mpr ⟨⟨n, u⟩, mem_range_self i⟩⟩
    refine ⟨Finset.univ.image a, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    simp only [vertices, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨a (Fin.clamp i n), ⟨Fin.clamp i n, rfl⟩, rfl⟩
  have hv (g : G) : eVariationOn (f g) univ = ⨆ s, L s g := by
    refine le_antisymm ?_ (iSup_le fun s ↦ eVariationOn.mono _ (subset_univ _))
    rw [variation_eq_sup]
    apply iSup_le
    intro n
    apply iSup_le
    intro u
    have hcont : Continuous (fun p : Partition n ↦
        partitionSum (fun a b ↦ edist (f g a) (f g b)) n p) :=
      continuous_partition (hT.comp (continuous_const.prodMk hγ)) n
    refine Dense.induction (hdense n) ?_ (isClosed_le hcont continuous_const) u
    intro p hp
    obtain ⟨s, hs⟩ := hcover n ⟨p, hp⟩
    rw [← variation_partition]
    exact le_iSup_of_le s (eVariationOn.mono _ hs)
  let d := fun a b : Time ↦ ∫⁻ g, edist (f g a) (f g b) ∂μ
  have hswap (n : ℕ) (u : Partition n) :
      partitionSum d n u =
        ∫⁻ g, eVariationOn (f g) (atIndex u '' Iic n) ∂μ := by
    simp_rw [variation_partition, partitionSum]
    symm
    apply lintegral_finsetSum
    intro i _
    exact ((hfg (atIndex u (i + 1))).edist (hfg (atIndex u i))).measurable
  change (⨆ n, ⨆ u : OMA.S_mo_136511.Partition n, partitionSum d n u) = ∫⁻ g, eVariationOn (f g) univ ∂μ
  refine le_antisymm (iSup_le fun n ↦ iSup_le fun u ↦ ?_) ?_
  · rw [hswap]
    exact lintegral_mono fun _ ↦ eVariationOn.mono _ (subset_univ _)
  · simp_rw [hv]
    rw [lintegral_iSup_directed_of_measurable hm (fun s t ↦ ⟨s ∪ t, hmono Finset.subset_union_left, hmono Finset.subset_union_right⟩)]
    apply iSup_le
    intro s
    obtain h | h := (vertices s).eq_empty_or_nonempty
    · simp [L, h]
    · obtain ⟨n, u, hu⟩ := enumerate (vertices s) h
      refine le_iSup_of_le n (le_iSup_of_le u ?_)
      simp_rw [hswap, hu]
      rfl
