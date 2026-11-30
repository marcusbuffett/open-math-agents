import OMAStatements.S_mo_377322
import Mathlib

open OMA.S_mo_377322

open MulOpposite

theorem OMA.solution : type_of% @OMA.S_mo_377322.main := by
  intro R M _ _ _ _ _
  let point (f : RegularBimoduleMaps R M) : CentralPoints R M :=
    ⟨f.1 1, fun r => by
      calc
        r • f.1 1 = f.1 (r * 1) := (f.2.1 r 1).symm
        _ = f.1 (1 * r) := by simp
        _ = op r • f.1 1 := f.2.2 1 r⟩
  let morphism (m : CentralPoints R M) : RegularBimoduleMaps R M :=
    ⟨{ toFun := fun r => r • m.1
       map_zero' := zero_smul _ _
       map_add' := fun a b => add_smul a b _ },
     fun a b => mul_smul a b _, fun a b => by
       change (a * b) • m.1 = op b • (a • m.1)
       rw [mul_smul, m.2 b, smul_comm a (op b)]⟩
  refine ⟨⟨point, morphism, ?_, ?_⟩, fun _ => rfl⟩
  · intro f
    apply Subtype.ext
    ext r
    change r • f.1 1 = f.1 r
    simpa using (f.2.1 r 1).symm
  · intro m
    apply Subtype.ext
    exact one_smul R m.1
