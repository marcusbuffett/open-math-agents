import OMAStatements.S_mo_455424

open OMA.S_mo_455424
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_455424.main := by
  intro X act
  constructor
  · rintro ⟨F, ⟨⟨hi, hcomp, hprod⟩, rfl⟩, _⟩
    exact ⟨⟨F (A := .unit) (B := .nat) (fun _ => (0 : ℕ)) ()⟩,
      hi .nat, hcomp .nat .nat .nat, hprod⟩
  · rintro ⟨⟨base⟩, hi, hcomp, hprod⟩
    let c (n : ℕ) : X := act (fun _ => n) base
    have hc (n : ℕ) (x : X) : act (fun _ => n) x = c n := by
      have hconst : ∀ p q : X, act (fun _ => n) p = act (fun _ => n) q := by
        intro p q
        obtain ⟨z, hz⟩ := hprod.2 (p, q)
        have hfirst := congrArg Prod.fst hz
        have hsecond := congrArg Prod.snd hz
        change act fstCode z = p at hfirst
        change act sndCode z = q at hsecond
        calc
          act (fun _ => n) p = act ((fun _ => n) ∘ fstCode) z := by rw [hcomp, Function.comp_apply, hfirst]
          _ = act ((fun _ => n) ∘ sndCode) z := rfl
          _ = act (fun _ => n) q := by rw [hcomp, Function.comp_apply, hsecond]
      exact hconst x base
    let F : Maps X := fun {A B} =>
      match A, B with
      | .unit, .unit => fun _ _ => ()
      | .nat, .unit => fun _ _ => ()
      | .unit, .nat => fun f _ => c (f ())
      | .nat, .nat => act
    refine ⟨F, ⟨⟨?_, ?_, hprod⟩, rfl⟩, ?_⟩
    · intro A
      cases A
      · funext u
        cases u
        rfl
      · exact hi
    · intro A B C f g
      cases A <;> cases B <;> cases C <;> funext x
      all_goals try exact Subsingleton.elim _ _
      · change c (g (f ())) = c (g ())
        rw [show f () = () from Subsingleton.elim _ _]
      · change c (g (f ())) = act g (c (f ()))
        change act (fun _ => g (f ())) base = (act g ∘ act (fun _ => f ())) base
        rw [← hcomp]
        rfl
      · change act (g ∘ f) x = c (g ())
        have hh : g ∘ f = fun _ => g () := by
          funext n
          exact congrArg g (Subsingleton.elim _ _)
        rw [hh, hc]
      · exact congrFun (hcomp f g) x
    · intro G hG
      obtain ⟨⟨_, hgcomp, _⟩, hgact⟩ := hG
      funext A B f x
      cases A <;> cases B
      all_goals try exact Subsingleton.elim _ _
      · have hg := congrFun
          (hgcomp .unit .nat .nat f (fun _ => f ())) x
        have hf : (fun _ : ℕ => f ()) ∘ f = f := by
          funext u
          cases u
          rfl
        rw [hf] at hg
        change G (A := .unit) (B := .nat) f x =
          G (A := .nat) (B := .nat) (fun _ => f ()) (G (A := .unit) (B := .nat) f x) at hg
        rw [hg, hgact, hc]
      · exact congrFun (congrFun hgact f) x
