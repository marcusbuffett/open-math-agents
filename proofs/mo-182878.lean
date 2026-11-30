import OMAStatements.S_mo_182878

open OMA.S_mo_182878

theorem OMA.solution : type_of% @OMA.S_mo_182878.main := by
  intro n B x
  classical
  have build (y : Finset (Fin n)) (hy : ∀ b ∈ B, ¬ b ⊆ y) :
      ∃ s ∈ candidates B, s ⊆ yᶜ := by
    have h (b : B) : ∃ i, i ∈ b.val ∧ i ∉ y := by
      by_contra! hn
      exact hy b.val b.property hn
    choose c hc using h
    refine ⟨B.attach.image c, ⟨c, fun b => (hc b).1, rfl⟩, ?_⟩
    intro i hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_compl.mpr (hc b).2
  have hits (s : Finset (Fin n)) (hs : s ∈ candidates B) :
      ∀ b ∈ B, ¬ b ⊆ sᶜ := by
    obtain ⟨c, hc, rfl⟩ := hs
    intro b hb hsub
    let b' : B := ⟨b, hb⟩
    exact (Finset.mem_compl.mp (hsub (hc b')))
      (Finset.mem_image.mpr ⟨b', Finset.mem_attach _ _, rfl⟩)
  constructor
  · rintro ⟨hx, hmax⟩
    have heq (s : Finset (Fin n)) (hs : s ∈ candidates B) (hsub : s ⊆ xᶜ) : s = xᶜ := by
      have he := hmax (sᶜ) (by simpa using compl_le_compl hsub) (hits s hs)
      simpa using congrArg (fun y : Finset (Fin n) => yᶜ) he
    obtain ⟨s, hs, hsub⟩ := build x hx
    exact ⟨heq s hs hsub ▸ hs, heq⟩
  · rintro ⟨hx, hmin⟩
    refine ⟨by simpa using hits (xᶜ) hx, ?_⟩
    intro y hxy hy
    obtain ⟨s, hs, hsy⟩ := build y hy
    have hsub : yᶜ ⊆ xᶜ := compl_le_compl hxy
    rw [hmin s hs (hsy.trans hsub)] at hsy
    exact hxy.antisymm (by simpa using compl_le_compl hsy) |>.symm
