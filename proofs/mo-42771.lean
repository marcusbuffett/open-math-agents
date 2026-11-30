import OMAStatements.S_mo_42771

open OMA.S_mo_42771
open scoped BigOperators

open SimpleGraph

private lemma crosses {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (S : Set V) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ s(x, y) ∈ p.edgeSet := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @cons a c b hac p ih =>
    by_cases hc : c ∈ S
    · obtain ⟨x, hx, y, hy, hxy, he⟩ := ih hc hb
      exact ⟨x, hx, y, hy, hxy, by simpa [Walk.edgeSet_cons] using Or.inr he⟩
    · exact ⟨a, ha, c, hc, hac, by simp [Walk.edgeSet_cons]⟩

theorem OMA.solution : type_of% @OMA.S_mo_42771.main := by
  classical
  intro V G I target ht p _ hd S hSI
  let vI (v : S) : I := ⟨v, hSI v.property⟩
  have hx (v : S) : ∃ e ∈ (p (vI v)).edgeSet,
      ∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧ e = s(a, b) := by
    obtain ⟨a, ha, b, hb, hab, he⟩ := crosses (p (vI v)) S v.property
      (fun h => ht (vI v) (hSI h))
    exact ⟨_, he, a, ha, b, hb, hab, rfl⟩
  let e (v : S) := (hx v).choose
  refine ⟨⟨fun v => ⟨e v, (hx v).choose_spec.2⟩, ?_⟩⟩
  intro v w hvw
  by_contra hn
  have heq : e v = e w := congrArg Subtype.val hvw
  have hv := (hx v).choose_spec.1
  have hw : e w ∈ (p (vI w)).edgeSet := (hx w).choose_spec.1
  rw [← heq] at hw
  exact Set.disjoint_left.mp
    (hd (show vI v ≠ vI w from fun h => hn (Subtype.ext (congrArg (fun z : I => z.1) h)))) hv hw
