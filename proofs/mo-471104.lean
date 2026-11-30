import OMAStatements.S_mo_471104
import Mathlib

open Filter Set OMA.S_mo_471104
open scoped SetRel Uniformity

theorem OMA.solution : type_of% @OMA.S_mo_471104.main := by
  intro X I Y U f
  let B : FilterBasis (X × X) :=
    { sets := {R | ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 = R}
      nonempty := ⟨univ, fun _ => univ, ⟨by simp, by simp, by simp, by simp⟩, rfl⟩
      inter_sets := by
        rintro _ _ ⟨E, ⟨Er, Es, Ec, Eu⟩, rfl⟩ ⟨F, ⟨Fr, Fs, Fc, Fu⟩, rfl⟩
        refine ⟨E 0 ∩ F 0, ⟨fun n => E n ∩ F n, ?_, rfl⟩, subset_rfl⟩
        refine ⟨fun n x => ⟨Er n x, Fr n x⟩, fun n x y h => ⟨Es n x y h.1, Fs n x y h.2⟩,
          ?_, fun n i => inter_mem (Eu n i) (Fu n i)⟩
        intro n p hp
        obtain ⟨a, ha, hb⟩ := hp
        exact ⟨Ec n ⟨a, ha.1, hb.1⟩, Fc n ⟨a, ha.2, hb.2⟩⟩ }
  let core := UniformSpace.Core.mkOfBasis B
    (by rintro _ ⟨E, hE, rfl⟩ x; exact hE.1 0 x)
    (by
      rintro _ ⟨E, hE, rfl⟩
      exact ⟨E 0, ⟨E, hE, rfl⟩, fun p hp => hE.2.1 0 p.1 p.2 hp⟩)
    (by
      rintro _ ⟨E, hE, rfl⟩
      have hs : IsEntourageChain U f (fun n => E (n + 1)) :=
        ⟨fun n => hE.1 (n + 1), fun n => hE.2.1 (n + 1),
          fun n => hE.2.2.1 (n + 1), fun n => hE.2.2.2 (n + 1)⟩
      exact ⟨E 1, ⟨_, hs, rfl⟩, hE.2.2.1 0⟩)
  let V := UniformSpace.ofCore core
  have hV (R : SetRel X X) : R ∈ @uniformity X V ↔
      ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R := by
    change R ∈ B.filter ↔ _
    rw [B.hasBasis.mem_iff]
    exact ⟨fun ⟨_, ⟨E, hE, rfl⟩, hsub⟩ => ⟨E, hE, hsub⟩,
      fun ⟨E, hE, hsub⟩ => ⟨E 0, ⟨E, hE, rfl⟩, hsub⟩⟩
  refine ⟨V, ?_, ?_, hV⟩
  · intro i
    apply uniformContinuous_def.mpr
    intro R hR
    obtain ⟨E, hE, hsub⟩ := (hV R).mp hR
    exact mem_of_superset (hE.2.2.2 0 i) (preimage_mono hsub)
  · intro W hW R hR
    let _ := W
    let S := {s : SetRel X X // s ∈ 𝓤 X ∧ ∀ x y, (x, y) ∈ s → (y, x) ∈ s}
    have step (s : SetRel X X) (hs : s ∈ 𝓤 X) : ∃ t : S, t.1 ○ t.1 ⊆ s := by
      obtain ⟨t, ht, hsym, hsub⟩ := comp_symm_mem_uniformity_sets hs
      exact ⟨⟨t, ht, fun _ _ h => hsym.symm _ _ h⟩, hsub⟩
    obtain ⟨s0, hs0⟩ := step R hR
    classical
    let s : ℕ → S := Nat.rec s0 (fun _ t => Classical.choose (step t.1 t.2.1))
    have hsq (n : ℕ) : (s (n + 1)).1 ○ (s (n + 1)).1 ⊆ (s n).1 :=
      Classical.choose_spec (step (s n).1 (s n).2.1)
    refine (hV R).mpr ⟨fun n => (s n).1, ⟨?_, fun n => (s n).2.2, hsq, ?_⟩, ?_⟩
    · exact fun n x => refl_mem_uniformity (s n).2.1
    · exact fun n i => uniformContinuous_def.mp (hW i) _ (s n).2.1
    · exact (subset_comp_self_of_mem_uniformity s0.2.1).trans hs0
