import OMAStatements.S_mo_481782
import Mathlib

open OMA.S_mo_481782

open MeasureTheory

variable {L : Type} [Lattice L] [BoundedOrder L] [Compl L]

lemma compl_join (h : OrthomodularLaws L) (a b : L) : (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ := by
  apply le_antisymm
  · exact le_inf (h.antitone_compl le_sup_left) (h.antitone_compl le_sup_right)
  · have ha : a ≤ (aᶜ ⊓ bᶜ)ᶜ := by
      simpa only [h.compl_compl] using h.antitone_compl (inf_le_left : aᶜ ⊓ bᶜ ≤ aᶜ)
    have hb : b ≤ (aᶜ ⊓ bᶜ)ᶜ := by
      simpa only [h.compl_compl] using h.antitone_compl (inf_le_right : aᶜ ⊓ bᶜ ≤ bᶜ)
    simpa only [h.compl_compl] using h.antitone_compl (sup_le ha hb)

lemma inf_join_eq (h : OrthomodularLaws L) {p a b : L}
    (ha : a ≤ p) (hb : b ≤ pᶜ) : (a ⊔ b) ⊓ p = a := by
  let q := (a ⊔ b) ⊓ p
  have haq : a ≤ q := le_inf le_sup_left ha
  have hq := h.orthomodular haq
  have hp : p ≤ bᶜ := by
    simpa only [h.compl_compl] using h.antitone_compl hb
  have hc : q ⊓ aᶜ ≤ (a ⊔ b)ᶜ := by
    rw [compl_join h]
    exact le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans hp))
  have hz : q ⊓ aᶜ = ⊥ :=
    bot_unique ((le_inf (inf_le_left.trans inf_le_left) hc).trans_eq (h.inf_compl _))
  rw [hz, sup_bot_eq] at hq
  exact hq

lemma latticeCut_surjective (h : OrthomodularLaws L) (p : L) :
    Function.Surjective (latticeCut p) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine ⟨a ⊔ b, Prod.ext (Subtype.ext (inf_join_eq h ha hb)) (Subtype.ext ?_)⟩
  have ha' : a ≤ pᶜᶜ := by rw [h.compl_compl]; exact Set.mem_Iic.mp ha
  change (a ⊔ b) ⊓ pᶜ = b
  rw [sup_comm]
  exact inf_join_eq h hb ha'

lemma lattice_cut_iff (h : OrthomodularLaws L) (p : L) :
    (∀ a : L, a = (a ⊓ p) ⊔ (a ⊓ pᶜ)) ↔
      ∃ e : L ≃o (Set.Iic p × Set.Iic pᶜ), ∀ a, e a = latticeCut p a := by
  constructor
  · intro hc
    have hle (a b : L) : latticeCut p a ≤ latticeCut p b ↔ a ≤ b := by
      constructor
      · rintro ⟨h₁, h₂⟩
        calc
          a = (a ⊓ p) ⊔ (a ⊓ pᶜ) := hc a
          _ ≤ (b ⊓ p) ⊔ (b ⊓ pᶜ) := sup_le_sup h₁ h₂
          _ = b := (hc b).symm
      · intro hab
        exact ⟨inf_le_inf_right _ hab, inf_le_inf_right _ hab⟩
    have hi : Function.Injective (latticeCut p) :=
      fun a b eq => le_antisymm ((hle a b).mp eq.le) ((hle b a).mp eq.ge)
    exact ⟨{ Equiv.ofBijective _ ⟨hi, latticeCut_surjective h p⟩ with
               map_rel_iff' := hle _ _ }, fun _ => rfl⟩
  · rintro ⟨e, he⟩ a
    let b := (a ⊓ p) ⊔ (a ⊓ pᶜ)
    apply e.injective
    rw [he, he]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change a ⊓ p = b ⊓ p
      exact (inf_join_eq h inf_le_right inf_le_right).symm
    · change a ⊓ pᶜ = b ⊓ pᶜ
      have hc : a ⊓ p ≤ pᶜᶜ := by rw [h.compl_compl]; exact inf_le_right
      dsimp [b]
      rw [sup_comm, inf_join_eq h inf_le_right hc]

lemma set_cut_bijective {X : Type} (A : Set X) : Function.Bijective (setCut A) := by
  refine ⟨?_, ?_⟩
  · intro U V h
    have h₁ : U ∩ A = V ∩ A := congrArg (fun p => p.1.val) h
    have h₂ : U ∩ Aᶜ = V ∩ Aᶜ := congrArg (fun p => p.2.val) h
    calc
      U = (U ∩ A) ∪ (U ∩ Aᶜ) := by ext; simp
      _ = (V ∩ A) ∪ (V ∩ Aᶜ) := by rw [h₁, h₂]
      _ = V := by ext; simp
  · rintro ⟨⟨U, hu⟩, ⟨V, hv⟩⟩
    refine ⟨U ∪ V, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · ext x
      have h₁ : x ∈ U → x ∈ A := @hu x
      have h₂ : x ∈ V → x ∉ A := @hv x
      change x ∈ (U ∪ V) ∩ A ↔ x ∈ U
      simp only [Set.mem_inter_iff, Set.mem_union]
      tauto
    · ext x
      have h₁ : x ∈ U → x ∈ A := @hu x
      have h₂ : x ∈ V → x ∉ A := @hv x
      change x ∈ (U ∪ V) ∩ Aᶜ ↔ x ∈ V
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      tauto

lemma cut_symmDiff {X : Type} (A U V : Set X) :
    symmDiff (U ∩ A) (V ∩ A) = symmDiff U V ∩ A := by
  ext
  simp only [symmDiff_def, Set.sup_eq_union, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
  tauto

theorem OMA.solution : type_of% @OMA.S_mo_481782.main := by
  constructor
  · intro L _ _ _ h p
    exact lattice_cut_iff h p
  · intro X μ A
    refine ⟨set_cut_bijective A, ?_⟩
    rw [OuterMeasure.IsCaratheodory]
    constructor
    · intro h U V
      rw [cut_symmDiff, cut_symmDiff]
      simpa only [Set.sdiff_eq] using h (symmDiff U V)
    · intro h U
      have hu := h U ∅
      have he (s : Set X) : symmDiff s ∅ = s := symmDiff_bot s
      rw [Set.empty_inter, Set.empty_inter, he, he, he] at hu
      simpa only [← Set.sdiff_eq] using hu
