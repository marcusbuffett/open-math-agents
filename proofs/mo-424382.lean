import OMAStatements.S_mo_424382

open OMA.S_mo_424382
open scoped BigOperators

open Set Cardinal TopologicalSpace
open scoped Cardinal

private theorem card_perfect (P : PerfectRealSet) : 𝔠 ≤ #P.val := by
  obtain ⟨f, hf, _, hinj⟩ := P.property.1.exists_nat_bool_injection P.property.2
  have h := mk_le_of_injective
    (f := fun n => (⟨f n, hf ⟨n, rfl⟩⟩ : P.val))
    (fun _ _ h => hinj (congrArg Subtype.val h))
  rw [Cardinal.mk_arrow, lift_id, lift_id, mk_bool, mk_nat, ← continuum] at h
  exact h

private theorem card_perfect_family : #PerfectRealSet ≤ 𝔠 := by
  obtain ⟨B, hcount, _, hbasis⟩ := exists_countable_basis ℝ
  let code (P : PerfectRealSet) : Set B := {U | U.val ⊆ P.valᶜ}
  have hinj : Function.Injective code := by
    intro P Q h
    have hset : {U ∈ B | U ⊆ P.valᶜ} = {U ∈ B | U ⊆ Q.valᶜ} := by
      ext U
      constructor
      · rintro ⟨hU, hP⟩
        exact ⟨hU, show (⟨U, hU⟩ : B) ∈ code Q from h ▸ hP⟩
      · rintro ⟨hU, hQ⟩
        exact ⟨hU, show (⟨U, hU⟩ : B) ∈ code P from h.symm ▸ hQ⟩
    have he := hbasis.open_eq_sUnion' P.property.1.closed.isOpen_compl
    have he' := hbasis.open_eq_sUnion' Q.property.1.closed.isOpen_compl
    apply Subtype.ext
    exact compl_injective (he.trans (hset ▸ he'.symm))
  calc
    #PerfectRealSet ≤ #(Set B) := mk_le_of_injective hinj
    _ = 2 ^ #B := mk_set
    _ ≤ 𝔠 := by
      rw [continuum]
      exact power_le_power_left two_ne_zero (le_aleph0_iff_set_countable.mpr hcount)

private theorem card_tasks : #(PerfectRealSet × ℝ) ≤ 𝔠 := by
  rw [mk_prod, lift_id, lift_id, mk_real]
  calc
    _ ≤ 𝔠 * 𝔠 := by
      gcongr
      exact card_perfect_family
    _ = _ := continuum_mul_self

private theorem choose_distinct (P : (𝔠 : Cardinal.{0}).ord.ToType → Set ℝ) (hP : ∀ i, 𝔠 ≤ #(P i)) :
    ∃ a : (𝔠 : Cardinal.{0}).ord.ToType → ℝ, Function.Injective a ∧ ∀ i, a i ∈ P i := by
  classical
  let I := (𝔠 : Cardinal.{0}).ord.ToType
  have fresh (i : I) (prev : ∀ j : I, j < i → ℝ) :
      ∃ r ∈ P i, ∀ j (hj : j < i), r ≠ prev j hj := by
    let old : Iio i → ℝ := fun j => prev j.val j.property
    have hI : #I = 𝔠 := by rw [show I = (𝔠 : Cardinal.{0}).ord.ToType from rfl, mk_toType, card_ord]
    have hinit : #(Iio i) < #I := Cardinal.mk_Iio_lt i (by
      rw [hI]
      exact (Ordinal.type_toType _).symm)
    have hsmall : #(range old) < 𝔠 := calc
      _ ≤ #(Iio i) := mk_range_le
      _ < #I := hinit
      _ = 𝔠 := hI
    have hnot : ¬ P i ⊆ range old :=
      fun hs => hsmall.not_ge ((hP i).trans (mk_le_mk_of_subset hs))
    obtain ⟨r, hr, hr'⟩ := not_subset.mp hnot
    exact ⟨r, hr, fun j hj he => hr' ⟨⟨j, hj⟩, he.symm⟩⟩
  let step (i : I) (prev : ∀ j : I, j < i → ℝ) := (fresh i prev).choose
  let a := wellFounded_lt.fix step
  have ha (i : I) : a i ∈ P i ∧ ∀ j (hj : j < i), a i ≠ a j := by
    rw [show a i = step i (fun j _ => a j) from WellFounded.fix_eq _ _ _]
    exact (fresh i (fun j _ => a j)).choose_spec
  refine ⟨a, ?_, fun i => (ha i).1⟩
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact ((ha j).2 i h he.symm).elim
  · exact h
  · exact ((ha i).2 j h he).elim

theorem OMA.solution : type_of% @OMA.S_mo_424382.main := by
  classical
  let allR : PerfectRealSet := ⟨univ, PerfectSpace.univ_perfect ℝ, ⟨0, mem_univ _⟩⟩
  constructor
  · intro K hK
    rintro ⟨g, hg⟩
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z ∉ K.val := by simpa [eq_univ_iff_forall] using hK
    have hh := (hg (z - g 0) allR).le (show g 0 + (z - g 0) ∈
        (fun x => g x + (z - g 0)) '' allR.val from ⟨0, mem_univ _, rfl⟩)
    exact hz (by simpa using hh)
  · intro f K
    constructor
    · rintro ⟨g, hg⟩ he
      exact hg 0 allR (by simp [he])
    · intro hK
      obtain ⟨z, hz⟩ : ∃ z : ℝ, z ∉ K.val := by simpa [eq_univ_iff_forall] using hK
      have hκ : #(PerfectRealSet × ℝ) ≤ #(𝔠 : Cardinal.{0}).ord.ToType := by
        rw [mk_toType, card_ord]
        exact card_tasks
      obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hκ
      let P : (𝔠 : Cardinal.{0}).ord.ToType → PerfectRealSet :=
        Function.extend e Prod.fst (fun _ => allR)
      have hp (p : PerfectRealSet × ℝ) : P (e p) = p.1 :=
        e.injective.extend_apply _ _ _
      obtain ⟨a, ha, hmem⟩ := choose_distinct (fun i => (P i).val)
        (fun i => card_perfect (P i))
      let d := a ∘ e
      have hd : Function.Injective d := ha.comp e.injective
      let g : ℝ → ℝ := Function.extend d (fun p => z - f p.2 (d p)) (fun _ => 0)
      refine ⟨g, fun i Q hsub => hz ?_⟩
      have hq : d (Q, i) ∈ Q.val := by
        have hm := hmem (e (Q, i))
        rw [hp (Q, i)] at hm
        exact hm
      have hg : g (d (Q, i)) = z - f i (d (Q, i)) := hd.extend_apply _ _ _
      apply hsub
      exact ⟨d (Q, i), hq, by change g (d (Q, i)) + f i (d (Q, i)) = z; rw [hg]; ring⟩
