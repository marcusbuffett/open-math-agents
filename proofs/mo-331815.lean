import OMAStatements.S_mo_331815
import Mathlib

open OMA.S_mo_331815
open scoped BigOperators

private theorem coords_eq (m : ℕ) :
    radiusCoords m = Finset.Icc (-(m.sqrt : ℤ)) (m.sqrt : ℤ) := by
  ext a
  simp only [radiusCoords, Finset.mem_map, Finset.mem_range,
    Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    change -(m.sqrt : ℤ) ≤ (i : ℤ) - m.sqrt ∧ (i : ℤ) - m.sqrt ≤ m.sqrt
    omega
  · rintro ⟨hl, hu⟩
    refine ⟨(a + m.sqrt).toNat, by omega, ?_⟩
    change ((a + m.sqrt).toNat : ℤ) - m.sqrt = a
    omega

private theorem admissibleFirst (m : ℕ) (a : ℤ) :
    a ∈ Finset.Icc (-(m.sqrt : ℤ)) (m.sqrt : ℤ) ↔ a.natAbs ^ 2 ≤ m := by
  rw [← Nat.le_sqrt', Finset.mem_Icc, ← abs_le]
  rw [← Int.natCast_natAbs]
  exact_mod_cast Iff.rfl

private def splitFirst (n m : ℕ) :
    latticeBall (n + 1) m ≃
      (a : ↥(Finset.Icc (-(m.sqrt : ℤ)) (m.sqrt : ℤ))) ×
        latticeBall n (m - (a : ℤ).natAbs ^ 2) where
  toFun x := by
    have hx := x.property
    rw [Fin.sum_univ_succ] at hx
    refine ⟨⟨x.val 0, (admissibleFirst m _).2 (by omega)⟩, ⟨fun i => x.val i.succ, ?_⟩⟩
    change (∑ i : Fin n, (x.val i.succ).natAbs ^ 2) ≤ m - (x.val 0).natAbs ^ 2
    omega
  invFun p := by
    refine ⟨Fin.cons p.1.val p.2.val, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have ha := (admissibleFirst m _).1 p.1.property
    have hx := p.2.property
    change (∑ i : Fin n, (p.2.val i).natAbs ^ 2) ≤ m - p.1.val.natAbs ^ 2 at hx
    omega
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp
  right_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨x, hx⟩⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    funext i
    change (Fin.cons (α := fun _ => ℤ) a x) i.succ = x i
    simp

theorem OMA.solution : type_of% @OMA.S_mo_331815.main := by
  classical
  intro n
  induction n with
  | zero =>
    intro m
    let e : latticeBall 0 m ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨Fin.elim0, by simp⟩,
        fun x => Subtype.ext (funext fun i => Fin.elim0 i), fun _ => rfl⟩
    letI := Fintype.ofEquiv Unit e.symm
    exact ⟨⟨inferInstance⟩, by simpa [ballCount] using Nat.card_congr e⟩
  | succ n ih =>
    intro m
    let I := ↥(Finset.Icc (-(m.sqrt : ℤ)) (m.sqrt : ℤ))
    letI (a : I) : Fintype (latticeBall n (m - (a : ℤ).natAbs ^ 2)) :=
      (ih _).1.some
    letI : Fintype (latticeBall (n + 1) m) := Fintype.ofEquiv _ (splitFirst n m).symm
    refine ⟨⟨inferInstance⟩, ?_⟩
    rw [Nat.card_congr (splitFirst n m), Nat.card_sigma, ballCount, coords_eq]
    simp_rw [(ih _).2]
    exact Finset.sum_coe_sort (Finset.Icc (-(m.sqrt : ℤ)) (m.sqrt : ℤ))
      (fun a : ℤ => ballCount n (m - a.natAbs ^ 2))
