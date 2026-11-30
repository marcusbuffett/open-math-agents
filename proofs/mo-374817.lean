import OMAStatements.S_mo_374817
import Mathlib

open OMA.S_mo_374817

variable {K : Type*} [Field K] {V : ℕ → Type*}
variable [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
variable {S T : Submodule K (∀ i, V i)}

noncomputable def prefixChoice (hS : Full S) (n : ℕ) (x : ∀ i, V i) : S :=
  (hS n x).choose

lemma prefixChoice_spec (hS : Full S) (n : ℕ) (x : ∀ i, V i) :
    SamePrefix n (prefixChoice hS n x : ∀ i, V i) x :=
  (hS n x).choose_spec

noncomputable def extend (hS : Full S) (e : S ≃ₗ[K] T) (x : ∀ i, V i) (i : ℕ) : V i :=
  (e (prefixChoice hS (i + 1) x) : ∀ j, V j) i

lemma extend_eq (hS : Full S) (e : S ≃ₗ[K] T)
    (he : ∀ n (s t : S), SamePrefix n (s : ∀ i, V i) t →
      SamePrefix n (e s : ∀ i, V i) (e t))
    {x : ∀ i, V i} {s : S} {n : ℕ} (hs : SamePrefix n (s : ∀ i, V i) x)
    {i : ℕ} (hi : i < n) :
    extend hS e x i = (e s : ∀ j, V j) i := by
  apply he (i+1) _ _ _ i (by omega)
  intro j hj
  exact (prefixChoice_spec hS (i+1) x j hj).trans (hs j (by omega)).symm

lemma extend_prefix (hS : Full S) (e : S ≃ₗ[K] T)
    (he : ∀ n (s t : S), SamePrefix n (s : ∀ i, V i) t →
      SamePrefix n (e s : ∀ i, V i) (e t))
    {n : ℕ} {x y : ∀ i, V i} (h : SamePrefix n x y) :
    SamePrefix n (extend hS e x) (extend hS e y) := by
  intro i hi
  let s := prefixChoice hS n x
  have hs := prefixChoice_spec hS n x
  have ht : SamePrefix n (s : ∀ j, V j) y := fun j hj => (hs j hj).trans (h j hj)
  exact (extend_eq hS e he hs hi).trans (extend_eq hS e he ht hi).symm

noncomputable def extendLinear (hS : Full S) (e : S ≃ₗ[K] T)
    (he : ∀ n (s t : S), SamePrefix n (s : ∀ i, V i) t →
      SamePrefix n (e s : ∀ i, V i) (e t)) :
    (∀ i, V i) →ₗ[K] (∀ i, V i) where
  toFun := extend hS e
  map_add' x y := by
    funext i
    let n := i + 1
    have hi : i < n := by omega
    let s := prefixChoice hS n x
    let t := prefixChoice hS n y
    have hs := prefixChoice_spec hS n x
    have ht := prefixChoice_spec hS n y
    have hst : SamePrefix n (↑(s + t) : ∀ j, V j) (x + y) := by
      intro j hj
      exact congrArg₂ (· + ·) (hs j hj) (ht j hj)
    change extend hS e (x + y) i = extend hS e x i + extend hS e y i
    rw [extend_eq hS e he hst hi, extend_eq hS e he hs hi, extend_eq hS e he ht hi, map_add]
    rfl
  map_smul' c x := by
    funext i
    let n := i + 1
    have hi : i < n := by omega
    let s := prefixChoice hS n x
    have hs := prefixChoice_spec hS n x
    have hcs : SamePrefix n (↑(c • s) : ∀ j, V j) (c • x) := by
      intro j hj
      exact congrArg (c • ·) (hs j hj)
    change extend hS e (c • x) i = c • extend hS e x i
    rw [extend_eq hS e he hcs hi, extend_eq hS e he hs hi, map_smul]
    rfl

lemma extend_inverse (hS : Full S) (hT : Full T) (e : S ≃ₗ[K] T)
    (he : ∀ n (s t : S), SamePrefix n (s : ∀ i, V i) t ↔
      SamePrefix n (e s : ∀ i, V i) (e t))
    (x : ∀ i, V i) :
    extend hT e.symm (extend hS e x) = x := by
  have hf n s t := (he n s t).mp
  have hg (n : ℕ) (s t : T) (h : SamePrefix n (s : ∀ j, V j) t) :
      SamePrefix n (e.symm s : ∀ j, V j) (e.symm t) := by
    apply (he n _ _).mpr
    simpa only [LinearEquiv.apply_symm_apply] using h
  funext i
  let n := i + 1
  let s := prefixChoice hS n x
  have hs := prefixChoice_spec hS n x
  have h : SamePrefix n (e s : ∀ j, V j) (extend hS e x) :=
    fun j hj => (extend_eq hS e hf hs hj).symm
  have hi : i < n := by omega
  rw [extend_eq hT e.symm hg h hi, LinearEquiv.symm_apply_apply]
  exact hs i hi

theorem OMA.solution : type_of% @OMA.S_mo_374817.main := by
  intro K _ V _ _ S T hS hT
  constructor
  · rintro ⟨e, he, hm⟩
    let e' : S ≃ₗ[K] T :=
      { toFun := fun s => ⟨e s, (hm s).mp s.property⟩
        invFun := fun t => ⟨e.symm t, (hm _).mpr (by simpa using t.property)⟩
        left_inv := fun s => Subtype.ext (e.symm_apply_apply s)
        right_inv := fun t => Subtype.ext (e.apply_symm_apply t)
        map_add' := fun s t => Subtype.ext (e.map_add s t)
        map_smul' := fun c s => Subtype.ext (e.map_smul c s) }
    exact ⟨e', fun n s t => he n s t⟩
  · rintro ⟨e, he⟩
    have hf n s t := (he n s t).mp
    have hg (n : ℕ) (s t : T) :
        SamePrefix n (s : ∀ i, V i) t ↔
        SamePrefix n (e.symm s : ∀ i, V i) (e.symm t) := by
      simpa only [LinearEquiv.apply_symm_apply] using (he n (e.symm s) (e.symm t)).symm
    let E : (∀ i, V i) ≃ₗ[K] (∀ i, V i) :=
      { extendLinear hS e hf with
        invFun := extend hT e.symm
        left_inv := extend_inverse hS hT e he
        right_inv := by
          intro y
          change extend hS e (extend hT e.symm y) = y
          simpa only [LinearEquiv.symm_symm] using extend_inverse hT hS e.symm hg y }
    refine ⟨E, ?_, ?_⟩
    · intro n x y
      constructor
      · exact extend_prefix hS e hf
      · intro h
        have H := extend_prefix hT e.symm (fun n s t => (hg n s t).mp) h
        change SamePrefix n (extend hS e x) (extend hS e y) at h
        change SamePrefix n (extend hT e.symm (extend hS e x))
          (extend hT e.symm (extend hS e y)) at H
        simpa only [extend_inverse hS hT e he] using H
    · intro x
      have maps (s : S) : E s = (e s : ∀ i, V i) := by
        funext i
        exact extend_eq hS e hf (fun _ _ => rfl : SamePrefix (i+1) (s : ∀ j, V j) s)
          (Nat.lt_succ_self i)
      constructor
      · intro hx
        rw [maps ⟨x, hx⟩]
        exact (e ⟨x, hx⟩).property
      · intro hy
        let t : T := ⟨E x, hy⟩
        have ht : E (e.symm t : S) = E x := by
          rw [maps, LinearEquiv.apply_symm_apply]
        exact E.injective ht ▸ (e.symm t).property
