import OMAStatements.S_mo_343904
import Mathlib

open CategoryTheory CategoryTheory.Category OMA.S_mo_343904

theorem OMA.solution : type_of% @OMA.S_mo_343904.main := by
  let T := Discrete PUnit.{1}
  let Q := Multiplicative (ZMod 2)
  let C := SingleObj Q
  let c : C := SingleObj.star Q
  let F : T ⥤ C := (Functor.const T).obj c
  let t : T := Discrete.mk PUnit.unit
  let e (x : Q) : F.obj t ≅ F.obj t := asIso (show F.obj t ⟶ F.obj t from x)
  let p (x : Q) : PullObj F F := ⟨t, t, e x⟩
  let label : Quot (PullRel (F := F) (G := F)) → Q :=
    Quot.lift (fun q => show Q from q.edge.hom) (by
      rintro a b ⟨u, v, w⟩
      simpa [F] using w.symm)
  refine ⟨T, T, C, inferInstanceAs (Groupoid (Discrete PUnit.{1})),
    inferInstanceAs (Groupoid (Discrete PUnit.{1})),
    inferInstanceAs (Groupoid (SingleObj (Multiplicative (ZMod 2)))), F, F, ?_⟩
  intro h
  let x : Q := Multiplicative.ofAdd (0 : ZMod 2)
  let y : Q := Multiplicative.ofAdd (1 : ZMod 2)
  have hp : comparison F F (Quot.mk _ (p x)) = comparison F F (Quot.mk _ (p y)) :=
    Subtype.ext rfl
  have hxy : x = y := by
    change label (Quot.mk _ (p x)) = label (Quot.mk _ (p y))
    exact congrArg label (h hp)
  have hne : x ≠ y := by decide
  exact hne hxy
