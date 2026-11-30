import OMAStatements.S_mo_385211

open OMA.S_mo_385211
open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

private def zeroRing : UnitlessCommRing := ⟨PUnit⟩

private def zeroInitial : IsInitial zeroRing :=
  IsInitial.ofUnique zeroRing (h := fun R => by
    change Unique (PUnit →ₙ+* R.carrier)
    refine ⟨⟨0⟩, fun f => ?_⟩
    ext x
    obtain rfl : x = PUnit.unit := Subsingleton.elim _ _
    exact map_zero f)

private def zeroTerminal : IsTerminal zeroRing :=
  IsTerminal.ofUnique zeroRing (h := fun R => by
    change Unique (R.carrier →ₙ+* PUnit)
    refine ⟨⟨0⟩, fun f => ?_⟩
    ext x)

theorem OMA.solution : type_of% @OMA.S_mo_385211.main := by
  rintro ⟨e⟩
  let X := e.inverse.obj (op zeroRing)
  have hi : IsInitial X := (initialOpOfTerminal zeroTerminal).isInitialObj e.inverse
  have ht : IsTerminal X := (terminalOpOfInitial zeroInitial).isTerminalObj e.inverse
  have hempty : IsEmpty X := isInitial_iff_isEmpty.mp ⟨hi⟩
  obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := ULift ℤ)).mpr inferInstance
  exact hempty.false (ht.from (Spec (CommRingCat.of _)) p)
