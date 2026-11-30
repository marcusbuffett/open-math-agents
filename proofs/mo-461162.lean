import OMAStatements.S_mo_461162
import Mathlib

open OMA.S_mo_461162

universe u v

open CategoryTheory Opposite TopologicalSpace TopCat

theorem OMA.solution : type_of% @OMA.S_mo_461162.main := by
  classical
  constructor
  · intro X _ F hF
    have hEmpty : Subsingleton (F.obj (op (⊥ : Opens X))) := by
      let E : PEmpty.{1} → Opens X := fun i => i.elim
      have he : iSup E = ⊥ := by simp [E]
      obtain ⟨s, _, hu⟩ := hF.isSheafUniqueGluing_types
        (U := E) (fun i => i.elim) (by intro i; exact i.elim)
      have hSub : Subsingleton (F.obj (op (iSup E))) :=
        ⟨fun a b => (hu a (fun i => i.elim)).trans (hu b (fun i => i.elim)).symm⟩
      rwa [he] at hSub
    intro U
    let W : U → Opens X := fun x => pointOpen (x : X)
    have hU : iSup W = U := by
      ext z
      change z ∈ (iSup W : Opens X) ↔ z ∈ U
      rw [Opens.mem_iSup]
      constructor
      · rintro ⟨x, hx⟩
        have e : z = (x : X) := hx
        rw [e]
        exact x.2
      · intro hz
        exact ⟨⟨z, hz⟩, rfl⟩
    have gluing (sf : ∀ x, F.obj (op (W x))) :
        ∃! s : F.obj (op U), pointRestrictions F U s = sf := by
      have hc : F.IsCompatible W sf := by
        intro i j
        by_cases hij : i = j
        · subst j
          rfl
        · have hd : W i ⊓ W j = ⊥ := by
            ext z
            change (z = (i : X) ∧ z = (j : X)) ↔ z ∈ (∅ : Set X)
            simp only [Set.mem_empty_iff_false, iff_false]
            exact fun ⟨hi, hj⟩ => hij (Subtype.ext (hi.symm.trans hj))
          have hs : Subsingleton (F.obj (op (W i ⊓ W j))) := hd.symm ▸ hEmpty
          exact hs.elim _ _
      have hu (V : Opens X) (e : iSup W = V) :
          ∃! s : F.obj (op V), ∀ x, F.map (homOfLE
            (show W x ≤ V from e ▸ le_iSup W x)).op s = sf x := by
        subst V
        exact hF.isSheafUniqueGluing_types sf hc
      obtain ⟨s, hs, huniq⟩ := hu U hU
      exact ⟨s, funext hs, fun t ht => huniq t (fun x => congrFun ht x)⟩
    constructor
    · intro s t e
      obtain ⟨r, _, h⟩ := gluing (pointRestrictions F U t)
      exact (h s e).trans (h t rfl).symm
    · intro sf
      obtain ⟨s, h, _⟩ := gluing sf
      exact ⟨s, h⟩
  · intro h
    let X : TopCat := TopCat.discrete.obj PUnit
    let U : Opens X := ⊥
    let F : X.Presheaf (Type _) := (Functor.const (Opens X)ᵒᵖ).obj PUnit
    have hF : F.IsSheaf := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types F).mpr (by
      intro ι W sf _
      refine ⟨PUnit.unit, fun _ => ?_, fun _ _ => ?_⟩
      · exact @Subsingleton.elim PUnit inferInstance _ _
      · exact @Subsingleton.elim PUnit inferInstance _ _)
    obtain ⟨e⟩ := h X F hF U
    obtain ⟨x, _⟩ := e PUnit.unit
    exact x.2
