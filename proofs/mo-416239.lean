import OMAStatements.S_mo_416239

open OMA.S_mo_416239
open scoped ENNReal

open CategoryTheory CategoryTheory.Limits Preorder
open scoped ENNReal

private theorem finitelyPresentable_snd_eq_bot (L : Type) [CompleteLattice L]
    (x : ULift.{0} (L × ℝ≥0∞)) [IsFinitelyPresentable.{0} x] : x.down.2 = ⊥ := by
  by_contra hn
  have hpos : (⊥ : ℝ≥0∞) < x.down.2 := bot_lt_iff_ne_bot.mpr hn
  let J := Set.Iio x.down.2
  have : Nonempty J := ⟨⟨⊥, hpos⟩⟩
  let f : J → ULift.{0} (L × ℝ≥0∞) := fun j => ⟨(x.down.1, j.1)⟩
  have hf : Monotone f := fun _ _ h => ⟨le_rfl, h⟩
  let F := hf.functor
  have hlub : IsLUB (Set.range F.obj) x := by
    constructor
    · rintro _ ⟨j, rfl⟩
      exact ⟨le_rfl, j.2.le⟩
    · intro y hy
      refine ⟨(hy ⟨⟨⊥, hpos⟩, rfl⟩).1, isLUB_Iio.2 ?_⟩
      intro j hj
      exact (hy ⟨⟨j, hj⟩, rfl⟩).2
  let C := colimitCoconeOfIsLUB F hlub
  obtain ⟨j, p, _⟩ := IsFinitelyPresentable.exists_hom_of_isColimit C.isColimit (𝟙 x)
  exact (not_le_of_gt j.2) (leOfHom p).2

theorem OMA.solution : type_of% @OMA.S_mo_416239.main := by
  intro L _ a b c habc
  have hc : HasColimits (ULift.{0} (L × ℝ≥0∞)) := by
    constructor
    intro J _
    constructor
    intro F
    exact (hasColimit_iff_hasLUB F).mpr ⟨_, isLUB_sSup _⟩
  have hl : HasLimits (ULift.{0} (L × ℝ≥0∞)) := by
    constructor
    intro J _
    constructor
    intro F
    exact (hasLimit_iff_hasGLB F).mpr ⟨_, isGLB_sInf _⟩
  refine ⟨inferInstance, hc, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | succ n => exact inferInstanceAs (PreservesFilteredColimits (𝟭 (ULift.{0} (L × ℝ≥0∞))))
    | zero =>
      constructor
      intro J _ hJ
      constructor
      intro K
      constructor
      intro q hq
      have : Nonempty J := IsFiltered.nonempty
      exact ⟨{ desc := fun s => s.ι.app (Classical.choice ‹Nonempty J›)
               fac := fun _ _ => Subsingleton.elim _ _
               uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩
  · refine ⟨⟨(a, ⊤)⟩, ?_⟩
    rintro ⟨r, hr⟩
    have hm := hr.l_sup (a₁ := ⟨(b, ⊤)⟩) (a₂ := ⟨(c, ⊤)⟩)
    exact habc (congrArg (fun z => z.down.1) hm).le
  · intro h
    have : Fact Cardinal.aleph0.IsRegular := Cardinal.fact_isRegular_aleph0
    obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator
      (ULift.{0} (L × ℝ≥0∞)) Cardinal.aleph0
    let x : ULift.{0} (L × ℝ≥0∞) := ⟨(⊥, ⊤)⟩
    obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape x
    have hbot (j : J) : (p.diag.obj j).down.2 = ⊥ := by
      have : IsFinitelyPresentable.{0} (p.diag.obj j) := hP.le_isCardinalPresentable _ (p.prop_diag_obj j)
      exact finitelyPresentable_snd_eq_bot L _
    have hlub := isLUB_of_isColimit _ p.isColimit
    have hx : x ≤ ⟨(⊤, ⊥)⟩ := hlub.2 (by
      rintro _ ⟨j, rfl⟩
      exact ⟨le_top, (hbot j).le⟩)
    exact (not_le_of_gt (show (⊥ : ℝ≥0∞) < ⊤ by simp)) hx.2
