import OMAStatements.S_mo_378032
import Mathlib

open OMA.S_mo_378032

open CategoryTheory Opposite TopologicalSpace Set TopologicalSpace.Opens Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_378032.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp'
      (forget AddCommGrpCat) (skyscrapers J)).mpr
    exact TopCat.Presheaf.toTypes_isSheaf _ (Values J)
  · intro I J h U f
    refine ⟨fun x j => if hi : j.val ∈ I then f x ⟨j.val, hi, j.property.2⟩ else 0, ?_⟩
    funext x j
    exact dif_pos j.property.1
  · intro U fs hfs
    let s : (skyscrapers univ).obj (op U) := fun x j =>
      fs (j.val + 1) x ⟨j.val, Nat.lt_succ_self _, j.property.2⟩
    have heq (n : ℕ) : (forgetFactors (subset_univ (stage n))).app (op U) s = fs n := by
      funext x j
      have hh := congrFun (congrFun (hfs (j.val + 1) n (Nat.succ_le_of_lt j.property.1)) x)
        ⟨j.val, Nat.lt_succ_self _, j.property.2⟩
      exact hh.symm
    refine ⟨s, heq, ?_⟩
    intro t ht
    funext x j
    exact congrFun (congrFun (ht (j.val + 1)) x) ⟨j.val, Nat.lt_succ_self _, j.property.2⟩
  · let U : Opens Line := ⊤
    let a : (skyscrapers univ).obj (op U) := fun _ _ => 0
    let b : (skyscrapers univ).obj (op U) := fun _ _ => 1
    refine ⟨a, b, ?_, ?_⟩
    · intro h
      obtain ⟨W, hW, i, j, he⟩ := (skyscrapers univ).germ_eq (0 : ℝ)
        (by trivial : (0 : ℝ) ∈ U) (by trivial : (0 : ℝ) ∈ U) a b h
      have ht : Tendsto point atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hm : ∀ᶠ k in atTop, point k ∈ W := ht.eventually (W.isOpen.mem_nhds hW)
      obtain ⟨k, hk⟩ := hm.exists
      have hv := congrFun (congrFun he ⟨point k, hk⟩) ⟨k, trivial, rfl⟩
      exact zero_ne_one (show (0 : ℤ) = 1 from hv)
    · intro n
      let S : Set ℝ := point '' stage n
      have hS : S.Finite := (finite_Iio n).image point
      let W : Opens Line := ⟨Sᶜ, hS.isClosed.isOpen_compl⟩
      have hW : (0 : ℝ) ∈ W := by
        rintro ⟨k, _, hk⟩
        have hpos : 0 < point k := by unfold point; positivity
        exact hpos.ne' hk
      apply (skyscrapers (stage n)).germ_ext W hW (homOfLE le_top) (homOfLE le_top)
      funext x k
      exact (x.property ⟨k.val, k.property.1, k.property.2⟩).elim
