import OMAStatements.S_mo_462715

open OMA.S_mo_462715
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_462715.main := by
  classical
  intro p n _ _ E _ i π hi he hp s γ hs hγ
  let : Module (ZMod p) E := AddCommGroup.zmodModule hp
  let B := Pi.basisFun (ZMod p) (Fin n)
  let σ : (Fin n → ZMod p) →ₗ[ZMod p] E := B.constr (ZMod p) (fun j => s (B j))
  let πₗ : E →ₗ[ZMod p] (Fin n → ZMod p) := AddMonoidHom.toZModLinearMap (n := p) π
  have hsplit : πₗ.comp σ = LinearMap.id := by
    apply B.ext
    intro j
    simp [σ, πₗ, hs]
  have hker (x : Fin n → ZMod p) : s x - σ.toFun x ∈ i.range := by
    rw [he, AddMonoidHom.mem_ker, map_sub, hs]
    have ht : π (σ.toFun x) = x := DFunLike.congr_fun hsplit x
    change x - π (σ.toFun x) = 0
    rw [ht, sub_self]
  choose b hb using hker
  refine ⟨b, fun x y => hi ?_⟩
  rw [hγ, map_sub, map_add, hb, hb, hb]
  have hσ : σ.toFun (x + y) = σ.toFun x + σ.toFun y := σ.map_add x y
  rw [hσ]
  abel
