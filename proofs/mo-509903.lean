import OMAStatements.S_mo_509903

open OMA.S_mo_509903 Set
open scoped TensorProduct Topology

theorem OMA.solution : type_of% @OMA.S_mo_509903.main := by
  intro k M N _ _ _ _ _ F G f
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hc
      apply continuous_def.2
      intro S hS
      intro x hx
      obtain ⟨n, hn⟩ := hS (f x) hx
      obtain ⟨m, hm⟩ := hc n
      refine ⟨m, fun y hy => hn (f y) ?_⟩
      rw [← map_sub]
      exact hm hy
    · intro h n
      have hOpen : IsOpen[G.topology] (G.level n : Set N) := by
        intro x hx
        refine ⟨n, fun y hy => ?_⟩
        change y ∈ G.level n
        simpa only [sub_add_cancel] using (G.level n).add_mem hy hx
      have hPre := (continuous_def.mp h) _ hOpen
      have h0 : (0 : M) ∈ f ⁻¹' (G.level n : Set N) := by simp
      obtain ⟨m, hm⟩ := hPre 0 h0
      exact ⟨m, fun y hy => hm y (by simpa using hy)⟩
  · apply TopologicalSpace.ext
    funext S
    apply propext
    constructor
    · intro h x hx
      obtain ⟨n, hn⟩ := h x hx
      exact ⟨n + 1, hn⟩
    · intro h x hx
      obtain ⟨n, hn⟩ := h x hx
      exact ⟨n, fun y hy => hn y (F.decreasing (Nat.le_succ n) hy)⟩
  · intro h
    classical
    let m (n : ℕ) := (h n).choose
    have hm (n : ℕ) : F.level (m n) ≤ (G.level n).comap f := (h n).choose_spec
    let q (n : ℕ) : F.completion →ₗ[k] N ⧸ G.level n :=
      ((F.level (m n)).mapQ (G.level n) f (hm n)).comp
        ((LinearMap.proj (m n)).comp F.completion.subtype)
    have hq (u : F.completion) : (fun n => q n u) ∈ G.completion := by
      intro i j hij
      let l := max (m i) (m j)
      obtain ⟨x, hx⟩ := (F.level l).mkQ_surjective (u.val l)
      have hComp (n : ℕ) (hn : m n ≤ l) : u.val (m n) = (F.level (m n)).mkQ x := by
        calc
          u.val (m n) = Submodule.factor (F.decreasing hn) (u.val l) :=
            (u.property (m n) l hn).symm
          _ = _ := by rw [← hx, Submodule.factor_mk]
      have hVal (n : ℕ) (hn : m n ≤ l) : q n u = (G.level n).mkQ (f x) := by
        change (F.level (m n)).mapQ (G.level n) f (hm n) (u.val (m n)) = _
        rw [hComp n hn]
        rfl
      change Submodule.factor (G.decreasing hij) (q j u) = q i u
      rw [hVal j (le_max_right _ _), hVal i (le_max_left _ _), Submodule.factor_mk]
    refine ⟨(LinearMap.pi q).codRestrict _ hq, ?_⟩
    ext x n
    change (F.level (m n)).mapQ (G.level n) f (hm n) ((F.level (m n)).mkQ x) =
      (G.level n).mkQ (f x)
    exact Submodule.mapQ_apply _ _ f x
  · intro M' N' _ _ _ _ F' G' a b ha hb n
    obtain ⟨i, hi⟩ := ha n
    obtain ⟨j, hj⟩ := hb n
    let p := max i j
    have hF : F.level p ≤ (F'.level n).comap a := (F.decreasing (le_max_left _ _)).trans hi
    have hG : G.level p ≤ (G'.level n).comap b := (G.decreasing (le_max_right _ _)).trans hj
    refine ⟨p, fun x hx => ?_⟩
    have e :
        (TensorProduct.map (F'.level n).mkQ (G'.level n).mkQ).comp (TensorProduct.map a b) =
          (TensorProduct.map ((F.level p).mapQ (F'.level n) a hF)
            ((G.level p).mapQ (G'.level n) b hG)).comp
            (TensorProduct.map (F.level p).mkQ (G.level p).mkQ) := by
      ext x y
      simp [Submodule.mapQ_apply]
    have h₀ : TensorProduct.map (F.level p).mkQ (G.level p).mkQ x = 0 := hx
    change ((TensorProduct.map (F'.level n).mkQ (G'.level n).mkQ).comp
      (TensorProduct.map a b)) x = 0
    rw [e, LinearMap.comp_apply, h₀, map_zero]
