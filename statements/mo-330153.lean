import Mathlib

/-! Source: https://mathoverflow.net/questions/330153 -/

namespace OMA.S_mo_330153

/-- Boolean algebra operations needed by maps preserving countable joins. -/
structure Ops (A : Type) where
  zero : A
  neg : A → A
  join : (ℕ → A) → A

/-- A Boolean algebra with designated suprema for sequences. -/
structure SigmaAlgebra (A : Type) extends BooleanAlgebra A where
  join : (ℕ → A) → A
  join_spec (a : ℕ → A) : IsLUB (Set.range a) (join a)

def SigmaAlgebra.ops {A : Type} (a : SigmaAlgebra A) : Ops A :=
  ⟨a.toBooleanAlgebra.bot, a.toBooleanAlgebra.compl, a.join⟩

def Preserves {A B : Type} (a : Ops A) (b : Ops B) (f : A → B) : Prop :=
  f a.zero = b.zero ∧
  (∀ x, f (a.neg x) = b.neg (f x)) ∧
  (∀ s, f (a.join s) = b.join (f ∘ s))

abbrev Hom {A B : Type} (a : Ops A) (b : Ops B) := {f : A → B // Preserves a b f}

def truth : Ops Prop := ⟨False, Not, fun s => ∃ n, s n⟩

abbrev Events (X : Type) [MeasurableSpace X] := {s : Set X // MeasurableSet s}

def events (X : Type) [MeasurableSpace X] : Ops (Events X) :=
  ⟨⟨∅, MeasurableSet.empty⟩, fun s => ⟨s.valᶜ, s.property.compl⟩,
    fun s => ⟨⋃ n, (s n).val, MeasurableSet.iUnion fun n => (s n).property⟩⟩

/-- A point, equivalently a countably complete ultrafilter. -/
abbrev Points {A : Type} (a : Ops A) := Hom a truth

def evalSet {A : Type} {a : Ops A} (x : A) : Set (Points a) := {p | p.val x}

instance spectrum {A : Type} (a : Ops A) : MeasurableSpace (Points a) where
  MeasurableSet' s := ∃ x : A, evalSet x = s
  measurableSet_empty := ⟨a.zero, by ext p; exact iff_of_eq p.property.1⟩
  measurableSet_compl := by
    rintro s ⟨x, rfl⟩
    exact ⟨a.neg x, by ext p; exact iff_of_eq (p.property.2.1 x)⟩
  measurableSet_iUnion := by
    intro s hs
    choose x hx using hs
    refine ⟨a.join x, ?_⟩
    ext p
    rw [Set.mem_iUnion]
    simp only [← hx]
    exact iff_of_eq (p.property.2.2 x)

def ev {A : Type} (a : Ops A) (x : A) : Events (Points a) :=
  ⟨evalSet x, ⟨x, rfl⟩⟩

def principal {X : Type} [MeasurableSpace X] (x : X) : Points (events X) :=
  ⟨fun s => x ∈ s.val, rfl, fun _ => rfl, fun _ => propext Set.mem_iUnion⟩

def transpose {X A : Type} [MeasurableSpace X] {a : Ops A}
    (h : Hom a (events X)) (x : X) : Points a :=
  ⟨fun s => (principal x).val (h.val s), by
    refine ⟨?_, ?_, ?_⟩
    · change (principal x).val (h.val a.zero) = False
      rw [h.property.1]; rfl
    · intro s
      change (principal x).val (h.val (a.neg s)) = ¬(principal x).val (h.val s)
      rw [h.property.2.1]; rfl
    · intro s
      change (principal x).val (h.val (a.join s)) = (∃ n, (principal x).val (h.val (s n)))
      rw [h.property.2.2]
      exact (principal x).property.2.2 _⟩

/-- The point adjunction for abstract σ-algebras is idempotent, and its fixed spaces are those whose countably complete ultrafilters are uniquely principal. -/
theorem main : (∀ (A X : Type) (a : SigmaAlgebra A) [MeasurableSpace X],
    ∃ e : Hom a.ops (events X) ≃ {f : X → Points a.ops // Measurable f},
      ∀ h x, (e h).val x = transpose h x) ∧
  (∀ (A : Type) (a : SigmaAlgebra A), Function.Bijective (@principal (Points a.ops) _)) ∧
  (∀ (X : Type) [MeasurableSpace X],
    (∃ e : X ≃ᵐ Points (events X), ∀ x, e x = principal x) ↔
      ∀ p : Points (events X), ∃! x : X, principal x = p) := by sorry

end OMA.S_mo_330153
