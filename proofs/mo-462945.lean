import OMAStatements.S_mo_462945
import Mathlib

open OMA.S_mo_462945

private def comp {S : Type*} {arity : S → ℕ} {n : ℕ} {X Y Z : Model arity n}
    (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  map x := g.map (f.map x)
  op s x := by rw [f.op, g.op]
  input i x := by rw [f.input, g.input]

private theorem eval_natural {S : Type*} {arity : S → ℕ} {n : ℕ}
    {valid : Model arity n → Prop} (F : Free valid 1) (t : F.model.carrier)
    {X Y : Model arity n} (hX : valid X) (hY : valid Y) (φ : Hom X Y) (x : X.carrier) :
    φ.map (eval F t X hX x) = eval F t Y hY (φ.map x) := by
  have h := F.lift_unique Y hY (fun _ => φ.map x) (comp φ (F.lift X hX (fun _ => x)))
    (fun j => by simp [comp, F.lift_gen])
  exact congrArg (fun f : Hom F.model Y => f.map t) h

private theorem operation_ext {S : Type*} {arity : S → ℕ} {n : ℕ}
    {valid : Model arity n → Prop} {η ξ : Operation valid} (h : η.apply = ξ.apply) : η = ξ := by
  cases η
  cases ξ
  cases h
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_462945.main := by
  intro S arity n valid F t
  have represented (η : Operation valid)
      (hη : η.apply (F 1).model (F 1).isValid ((F 1).gen 0) = t)
      (X) (hX : valid X) (x : X.carrier) :
      η.apply X hX x = eval (F 1) t X hX x := by
    have h := η.natural (F 1).model X (F 1).isValid hX
      ((F 1).lift X hX (fun _ => x)) ((F 1).gen 0)
    simpa [eval, hη, (F 1).lift_gen] using h.symm
  constructor
  · intro tests
    let η : Operation valid :=
      { apply := eval (F 1) t
        preserves := by
          intro X hX s x
          let A := F (arity s)
          let φ := A.lift X hX x
          have hx (j : Fin (arity s)) : φ.map (A.gen j) = x j := A.lift_gen X hX x j
          have h := congrArg φ.map (tests s)
          change φ.map (eval (F 1) t A.model A.isValid (A.model.op s A.gen)) =
            φ.map (A.model.op s (fun j => eval (F 1) t A.model A.isValid (A.gen j))) at h
          simpa only [eval_natural (F 1) t A.isValid hX φ, φ.op, hx] using h
        natural := fun _ _ hX hY φ x => eval_natural (F 1) t hX hY φ x }
    refine ⟨η, ?_, ?_⟩
    · let A := F 1
      let idHom : Hom A.model A.model :=
        { map := id, op := fun _ _ => rfl, input := fun _ _ => rfl }
      have heq : idHom = A.lift A.model A.isValid (fun _ => A.gen 0) :=
        A.lift_unique A.model A.isValid _ idHom (fun j => by fin_cases j; rfl)
      exact (congrArg (fun f : Hom A.model A.model => f.map t) heq).symm
    · intro ξ hξ
      have hh : ξ.apply = η.apply := by
        funext X hX x
        exact represented ξ hξ X hX x
      exact operation_ext hh
  · rintro ⟨η, hη, _⟩ s
    simpa only [represented η hη] using
      η.preserves (F (arity s)).model (F (arity s)).isValid s (F (arity s)).gen
