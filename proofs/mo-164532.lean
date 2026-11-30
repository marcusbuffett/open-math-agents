import OMAStatements.S_mo_164532
import Mathlib

open OMA.S_mo_164532

theorem OMA.solution : type_of% @OMA.S_mo_164532.main := by
  classical
  intro K V _ _ _ m n M
  let B := operatorBlock M
  let p := LinearMap.range B
  let l : (Fin m → Module.End K V) ≃ₗ[K] ((Fin m → V) →ₗ[K] V) :=
    LinearMap.lsum K (fun _ : Fin m => V) K
  have hsingle (x : Fin m → Module.End K V) (j : Fin n) (v : V) :
      operatorRow x (B (Pi.single j v)) = ∑ i, x i (M i j v) := by
    have hB (i : Fin m) : B (Pi.single j v) i = M i j v :=
      LinearMap.lsum_piSingle K (fun _ => V) K (M i) j v
    simp [operatorRow, LinearMap.lsum_apply, hB]
  have hker (x : LeftSolutions M) : p ≤ LinearMap.ker (operatorRow x.1) := by
    rintro w ⟨y, rfl⟩
    change operatorRow x.1 (B y) = 0
    let F := (operatorRow x.1).comp B
    change F y = 0
    rw [← Finset.univ_sum_single y, map_sum]
    exact Finset.sum_eq_zero (fun j _ => (hsingle x.1 j (y j)).trans (x.2 j (y j)))
  let factor (x : LeftSolutions M) := p.liftQ (operatorRow x.1) (hker x)
  let recover (g : ((Fin m → V) ⧸ p) →ₗ[K] V) : LeftSolutions M :=
    ⟨l.symm (g.comp p.mkQ), fun j v => by
      rw [← hsingle]
      change l (l.symm (g.comp p.mkQ)) (B (Pi.single j v)) = 0
      rw [l.apply_symm_apply]
      change g (p.mkQ (B (Pi.single j v))) = 0
      have hzero : p.mkQ (B (Pi.single j v)) = 0 :=
        (Submodule.Quotient.mk_eq_zero p).mpr ⟨_, rfl⟩
      rw [hzero, map_zero]⟩
  refine ⟨⟨factor, recover, ?_, ?_⟩, fun x => p.liftQ_mkQ (operatorRow x.1) (hker x)⟩
  · intro x
    apply Subtype.ext
    change l.symm ((p.liftQ (operatorRow x.1) (hker x)).comp p.mkQ) = x.1
    rw [p.liftQ_mkQ]
    exact l.symm_apply_apply x.1
  · intro g
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := p.mkQ_surjective y
    change (p.liftQ (operatorRow (recover g).1) (hker (recover g))) (Submodule.Quotient.mk v) = g (p.mkQ v)
    rw [Submodule.liftQ_apply]
    change l (l.symm (g.comp p.mkQ)) v = g (p.mkQ v)
    rw [l.apply_symm_apply]
    rfl
