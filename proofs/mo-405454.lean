import OMAStatements.S_mo_405454

open OMA.S_mo_405454
open scoped BigOperators

open BoxIntegral

theorem OMA.solution : type_of% @OMA.S_mo_405454.main := by
  intro I u hu hsup hmct
  constructor
  · intro f hf
    let s : ℕ → Line → ℝ := Nat.rec (f 0) (fun n g => g ⊔ f (n + 1))
    have hs (n : ℕ) : HK I (s n) ∧ s n ≤ u := by
      induction n with
      | zero => exact hf 0
      | succ n ih =>
        exact ⟨hsup _ _ ih.1 (hf (n + 1)).1 ih.2 (hf (n + 1)).2,
          sup_le ih.2 (hf (n + 1)).2⟩
    have hm : Monotone s := monotone_nat_of_le_succ fun _ => le_sup_left
    have hfs (n : ℕ) : f n ≤ s n := by
      cases n with
      | zero => exact le_rfl
      | succ n => exact le_sup_right
    let g (x : Line) := ⨆ n, s n x
    have hgu : g ≤ u := fun x => ciSup_le fun n => hs n |>.2 x
    refine ⟨g, hmct s hm hs, hgu, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ x
      exact (hfs n x).trans (le_ciSup ⟨u x, by rintro _ ⟨i, rfl⟩; exact (hs i).2 x⟩ n)
    · intro a ha x
      apply ciSup_le
      intro n
      have hle (n : ℕ) : s n ≤ a := by
        induction n with
        | zero => exact ha ⟨0, rfl⟩
        | succ n ih => exact sup_le ih (ha ⟨n + 1, rfl⟩)
      exact hle n x
  · let f (n : ℕ) : Line → ℝ := fun x => u x - n
    refine ⟨f, fun n => ⟨hu.sub (integrable_const _), fun x => sub_le_self _ (by positivity)⟩, ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (u 0 - a 0)
    have h := ha (show f n ∈ Set.range f from ⟨n, rfl⟩) (0 : Line)
    dsimp [f] at h
    linarith
