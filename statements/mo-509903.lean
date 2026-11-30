import Mathlib

/-! Source: https://mathoverflow.net/questions/509903 -/

namespace OMA.S_mo_509903

open Set
open scoped TensorProduct Topology

section
variable {k M : Type} [Field k] [AddCommGroup M] [Module k M]

/-- A decreasing sequence of subspaces. -/
structure Filtration where
  level : ℕ → Submodule k M
  decreasing : Antitone level

/-- The topology with the filtration subspaces as a basis at zero. -/
abbrev Filtration.topology (F : Filtration (k := k) (M := M)) : TopologicalSpace M where
  IsOpen S := ∀ x ∈ S, ∃ n, ∀ y, y - x ∈ F.level n → y ∈ S
  isOpen_univ := fun _ _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := by
    intro S T hS hT x hx
    obtain ⟨i, hi⟩ := hS x hx.1
    obtain ⟨j, hj⟩ := hT x hx.2
    exact ⟨max i j, fun y hy => ⟨hi y (F.decreasing (le_max_left _ _) hy),
      hj y (F.decreasing (le_max_right _ _) hy)⟩⟩
  isOpen_sUnion := by
    intro A hA x hx
    obtain ⟨S, hS, hxS⟩ := Set.mem_sUnion.mp hx
    obtain ⟨n, hn⟩ := hA S hS x hxS
    exact ⟨n, fun y hy => Set.mem_sUnion.mpr ⟨S, hS, hn y hy⟩⟩

/-- Delete the first step of a filtration. -/
def Filtration.shift (F : Filtration (k := k) (M := M)) : Filtration (k := k) (M := M) :=
  ⟨fun n => F.level (n + 1), fun _ _ h => F.decreasing (Nat.succ_le_succ h)⟩

/-- The inverse limit of the discrete quotients by the filtration subspaces. -/
def Filtration.completion (F : Filtration (k := k) (M := M)) :
    Submodule k ((n : ℕ) → M ⧸ F.level n) where
  carrier := {u | ∀ i j (h : i ≤ j), Submodule.factor (F.decreasing h) (u j) = u i}
  zero_mem' := by intro i j h; exact map_zero _
  add_mem' := by
    intro u v hu hv i j h
    change Submodule.factor (F.decreasing h) (u j + v j) = u i + v i
    rw [map_add, hu i j h, hv i j h]
  smul_mem' := by intro a u hu i j h; exact (map_smul _ _ _).trans (by rw [hu i j h])

/-- Send an element to its compatible residues. -/
def Filtration.residues (F : Filtration (k := k) (M := M)) : M →ₗ[k] F.completion :=
  (LinearMap.pi fun n => (F.level n).mkQ).codRestrict _ fun x _i _j h =>
    Submodule.factor_mk (F.decreasing h) x

end

section
variable {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- The continuity condition expressed entirely in terms of filtration levels. -/
def Cofinal (F : Filtration (k := k) (M := M)) (G : Filtration (k := k) (M := N))
    (f : M →ₗ[k] N) : Prop :=
  ∀ n, ∃ m, F.level m ≤ (G.level n).comap f

/-- The filtration on the algebraic tensor product induced by the tensors of the quotients. -/
def tensorFiltration (F : Filtration (k := k) (M := M)) (G : Filtration (k := k) (M := N)) :
    Filtration (k := k) (M := M ⊗[k] N) where
  level n := LinearMap.ker (TensorProduct.map (F.level n).mkQ (G.level n).mkQ)
  decreasing := by
    intro i j h x hx
    have hMap :
        TensorProduct.map (F.level i).mkQ (G.level i).mkQ =
          (TensorProduct.map (Submodule.factor (F.decreasing h))
            (Submodule.factor (G.decreasing h))).comp
            (TensorProduct.map (F.level j).mkQ (G.level j).mkQ) := by
      ext a b
      simp
    change TensorProduct.map (F.level j).mkQ (G.level j).mkQ x = 0 at hx
    change TensorProduct.map (F.level i).mkQ (G.level i).mkQ x = 0
    rw [hMap, LinearMap.comp_apply, hx, map_zero]

/-- Complete the tensor product by taking the displayed inverse limit. -/
abbrev CompletedTensor (F : Filtration (k := k) (M := M))
    (G : Filtration (k := k) (M := N)) := (tensorFiltration F G).completion

end

/-- Continuous linear maps between filtered spaces are exactly the cofinal filtration maps, which respect shifts and induce the maps used for completed tensor products. -/
theorem main : ∀ {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (F : Filtration (k := k) (M := M)) (G : Filtration (k := k) (M := N))
    (f : M →ₗ[k] N),
    (Cofinal F G f ↔ Continuous[F.topology, G.topology] f) ∧
    F.shift.topology = F.topology ∧
    (Cofinal F G f → ∃ g : F.completion →ₗ[k] G.completion,
      g.comp F.residues = G.residues.comp f) ∧
    ∀ {M' N' : Type} [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']
      (F' : Filtration (k := k) (M := M')) (G' : Filtration (k := k) (M := N'))
      (a : M →ₗ[k] M') (b : N →ₗ[k] N'),
      Cofinal F F' a → Cofinal G G' b →
      Cofinal (tensorFiltration F G) (tensorFiltration F' G') (TensorProduct.map a b) := by sorry

end OMA.S_mo_509903
