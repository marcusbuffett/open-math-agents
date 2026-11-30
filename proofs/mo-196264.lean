import OMAStatements.S_mo_196264

open OMA.S_mo_196264

universe u v w

private theorem coordinate_spec {G : Type u} [CommGroup G] {T : Type v}
    [MulAction G T] (hT : ∀ y z : T, ∃! g : G, g • y = z) (y z : T) :
    coordinate hT y z • y = z :=
  (Classical.choose_spec (hT y z)).1

private theorem coordinate_unique {G : Type u} [CommGroup G] {T : Type v}
    [MulAction G T] (hT : ∀ y z : T, ∃! g : G, g • y = z)
    {y z : T} {g : G} (hg : g • y = z) : coordinate hT y z = g :=
  ((Classical.choose_spec (hT y z)).2 g hg).symm

theorem OMA.solution : type_of% @OMA.S_mo_196264.main := by
  intro G _ T _ Γ _ _ _ hT
  have diagonal (y : T) : coordinate hT y y = 1 :=
    coordinate_unique hT (one_smul G y)
  refine ⟨?_, ?_, ?_⟩
  · intro y σ
    rw [diagonal, diagonal, inv_one, one_mul]
  · intro y z σ
    obtain ⟨g, hg, _⟩ := hT y z
    symm
    apply coordinate_unique hT
    calc
      coordinate hT y (σ • y) • z =
          coordinate hT y (σ • y) • (g • y) := by rw [hg]
      _ = g • (coordinate hT y (σ • y) • y) := by simp only [← mul_smul, mul_comm]
      _ = σ • z := by rw [coordinate_spec, ← smul_comm, hg]
  · intro y
    refine ⟨{ toFun := fun σ => coordinate hT y (σ • y)
              map_one' := by simpa only [one_smul] using diagonal y
              map_mul' := ?_ }, fun _ => rfl⟩
    intro σ τ
    apply coordinate_unique hT
    calc
      (coordinate hT y (σ • y) * coordinate hT y (τ • y)) • y =
          coordinate hT y (τ • y) • (coordinate hT y (σ • y) • y) := by
            rw [mul_comm, mul_smul]
      _ = coordinate hT y (τ • y) • (σ • y) := by rw [coordinate_spec]
      _ = σ • (coordinate hT y (τ • y) • y) := (smul_comm σ _ y).symm
      _ = (σ * τ) • y := by rw [coordinate_spec, mul_smul]
