import OMAStatements.S_mo_74632

open OMA.S_mo_74632 Submodule
open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_mo_74632.main := by
  intro k m n A _ G M L
  classical
  constructor
  · obtain ⟨r, b⟩ := L.basisOfPid (Pi.basisFun ℤ (Fin n))
    exact ⟨r, ⟨b⟩⟩
  · intro r b u
    let ortho (x : Fin n → ZMod k) : (Fin n → ZMod k) →ₗ[ZMod k] ZMod k :=
      { toFun := fun y => ∑ j, y j * x j
        map_add' := fun y z => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a y => by simp [mul_assoc, Finset.mul_sum] }
    have hswap (x y : Fin n → ZMod k) : ortho x y = ortho y x := by
      change (∑ j, y j * x j) = ∑ j, x j * y j
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    have hm (x : Fin n → ZMod k) :
        (∀ v ∈ M, (ortho x) v = 0) ↔ ∀ i, (ortho x) (G i) = 0 := by
      constructor
      · intro h i
        exact h (G i) (subset_span (Set.mem_range_self i))
      · intro h
        have hle : M ≤ LinearMap.ker (ortho x) := by
          apply span_le.mpr
          rintro _ ⟨i, rfl⟩
          exact h i
        exact fun v hv => hle hv
    have hL (x : Fin n → ℤ) :
        x ∈ L ↔ ∀ i, (ortho (reduceVector k n x)) (G i) = 0 := by
      change (reduceVector k m (A.mulVec x) = 0) ↔ _
      rw [funext_iff]
      simp [reduceVector, Matrix.mulVec, dotProduct, G, ortho]
    change (∀ v ∈ M, (ortho u) v = 0) ↔ _
    rw [hm]
    constructor
    · intro hu
      choose x hx using fun j => ZMod.intCast_surjective (u j)
      have he : reduceVector k n x = u := funext hx
      have hl : x ∈ L := (hL x).mpr (by rw [he]; exact hu)
      let y : L := ⟨x, hl⟩
      have hsum := congrArg (fun z : L => reduceVector k n z.val) (b.sum_repr y)
      have hs : (∑ i, ((b.repr y i : ℤ) : ZMod k) • reduceVector k n (b i).val) = u := by
        change reduceVector k n (↑(∑ i, b.repr y i • b i)) = reduceVector k n x at hsum
        simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
          Int.cast_smul_eq_zsmul (ZMod k), RingHom.id_apply, he] using hsum
      rw [← hs]
      exact Submodule.sum_mem _ (fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i)))
    · intro h i
      have hle : span (ZMod k) (Set.range fun i => reduceVector k n (b i).val) ≤
          LinearMap.ker (ortho (G i)) := by
        apply span_le.mpr
        rintro _ ⟨j, rfl⟩
        change (ortho (G i)) (reduceVector k n (b j).val) = 0
        rw [hswap]
        exact (hL (b j).val).mp (b j).property i
      change (ortho u) (G i) = 0
      have hzero : (ortho (G i)) u = 0 := hle h
      exact (hswap u (G i)).trans hzero
