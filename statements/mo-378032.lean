import Mathlib

/-!
# Stalks of limit sheaves

Source: https://mathoverflow.net/questions/378032
Credit: @marcusbuffett

Even sectionwise split surjective transition maps do not force the
comparison from the stalk of an inverse limit to the inverse limit of
the stalks to be injective. Take the tower of finite products of
integer skyscraper sheaves at 1/(j+1) on the real line. The sections of
the limit are the compatible families of sections of those products.
The zero and all-ones sections have distinct germs at zero but agree
at every finite stage on some neighborhood of zero.
-/

namespace OMA.S_mo_378032

open CategoryTheory Opposite TopologicalSpace Set TopologicalSpace.Opens

abbrev Line := TopCat.of ℝ

noncomputable def point (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

abbrev Values (J : Set ℕ) (x : Line) := {j : ℕ // j ∈ J ∧ point j = x} → ℤ

def skyscrapers (J : Set ℕ) : Line.Presheaf AddCommGrpCat where
  obj U := AddCommGrpCat.of (∀ x : U.unop, Values J x)
  map {U V} f := AddCommGrpCat.ofHom
    { toFun := fun s x => s ⟨x.val, (leOfHom f.unop) x.property⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id := by intros; rfl
  map_comp := by intros; rfl

def forgetFactors {I J : Set ℕ} (h : I ⊆ J) : skyscrapers J ⟶ skyscrapers I where
  app U := AddCommGrpCat.ofHom
    { toFun := fun (s : ∀ x : U.unop, Values J x) x j =>
        s x ⟨j.val, h j.property.1, j.property.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality := by intros; rfl

def stage (n : ℕ) : Set ℕ := Iio n

theorem main :
    (∀ J : Set ℕ, (skyscrapers J).IsSheaf) ∧
    (∀ (I J : Set ℕ) (h : I ⊆ J) (U : Opens Line),
      Function.Surjective ((forgetFactors h).app (op U))) ∧
    (∀ (U : Opens Line)
      (f : ∀ n, (skyscrapers (stage n)).obj (op U)),
      (∀ n m (h : n ≤ m), (forgetFactors (Iio_subset_Iio h)).app (op U) (f m) = f n) →
        ∃! s : (skyscrapers univ).obj (op U),
          ∀ n, (forgetFactors (subset_univ (stage n))).app (op U) s = f n) ∧
    ∃ a b : (skyscrapers univ).obj (op (⊤ : Opens Line)),
       (skyscrapers univ).Γgerm (0 : ℝ) a ≠ (skyscrapers univ).Γgerm (0 : ℝ) b ∧
       ∀ n : ℕ,
         let p := (forgetFactors (subset_univ (stage n))).app (op (⊤ : Opens Line))
         (skyscrapers (stage n)).Γgerm (0 : ℝ) (p a) =
           (skyscrapers (stage n)).Γgerm (0 : ℝ) (p b) := by
  sorry

end OMA.S_mo_378032
