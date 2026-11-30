import OMAStatements.S_mo_350950

open LinearMap Submodule OMA.S_mo_350950

theorem OMA.solution : type_of% @OMA.S_mo_350950.main := by
  intro k X Y _ _ _ _ _ f b g
  let d := liftMap f b g
  change ∀ [Module.Finite k f.ker] [Module.Finite k (X ⧸ f.range)]
    [Module.Finite k d.ker] [Module.Finite k ((X × Y) ⧸ d.range)], _
  intro _ _ _ _
  have hd (x : X × Y) : d x = (f x.1 + b x.2, g x.2) := rfl
  have hdker (x : d.ker) : f x.val.1 + b x.val.2 = 0 ∧ g x.val.2 = 0 := by
    have hx := mem_ker.mp x.property
    rw [hd] at hx
    exact Prod.mk.inj hx
  let p : d.ker →ₗ[k] g.ker := ((LinearMap.snd k X Y).comp d.ker.subtype).codRestrict _
    fun x => mem_ker.mpr (hdker x).2
  let δ : g.ker →ₗ[k] (X ⧸ f.range) := f.range.mkQ.comp (b.comp g.ker.subtype)
  have hpker : p.ker ≃ₗ[k] f.ker := by
    refine
      { toFun := fun x => ⟨x.val.val.1, mem_ker.mpr ?_⟩
        invFun := fun x => ⟨⟨(x.val, 0), by simp [mem_ker, hd, mem_ker.mp x.property]⟩, by
          apply mem_ker.mpr
          apply Subtype.ext
          rfl⟩
        left_inv := ?_
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    · have hx : x.val.val.2 = 0 := congrArg Subtype.val (mem_ker.mp x.property)
      simpa [hx] using (hdker x.val).1
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext rfl (congrArg Subtype.val (mem_ker.mp x.property)).symm
  have hpδ : p.range = δ.ker := by
    ext y
    rw [mem_range, mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      change f.range.mkQ (b x.val.2) = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨-x.val.1, by simp only [map_neg]; exact eq_neg_of_add_eq_zero_right (hdker x).1 |>.symm⟩
    · intro hy
      have hy' : b y.val ∈ f.range := (Submodule.Quotient.mk_eq_zero _).mp hy
      obtain ⟨x, hx⟩ := hy'
      refine ⟨⟨(-x, y.val), ?_⟩, Subtype.ext rfl⟩
      rw [mem_ker, hd]
      simp [hx, mem_ker.mp y.property]
  let Q₀ : X →ₗ[k] ((X × Y) ⧸ d.range) := d.range.mkQ.comp (LinearMap.inl k X Y)
  let R₀ : (X × Y) →ₗ[k] (Y ⧸ g.range) := g.range.mkQ.comp (LinearMap.snd k X Y)
  let q : (X ⧸ f.range) →ₗ[k] ((X × Y) ⧸ d.range) := f.range.liftQ Q₀ (by
    rintro _ ⟨x, rfl⟩
    apply mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨(x, 0), by simp [hd]⟩)
  let r : ((X × Y) ⧸ d.range) →ₗ[k] (Y ⧸ g.range) := d.range.liftQ R₀ (by
    rintro _ ⟨x, rfl⟩
    apply mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨x.2, rfl⟩)
  have hδq : δ.range = q.ker := by
    ext u
    obtain ⟨a, rfl⟩ := f.range.mkQ_surjective u
    rw [mem_range, mem_ker]
    constructor
    · rintro ⟨y, hy⟩
      rw [← hy]
      change d.range.mkQ (b y.val, 0) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨(0, y.val), by simp [hd, mem_ker.mp y.property]⟩
    · intro hu
      change d.range.mkQ (a, 0) = 0 at hu
      obtain ⟨⟨x, y⟩, hxy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hu
      have hy : g y = 0 := congrArg Prod.snd hxy
      have hx : f x + b y = a := congrArg Prod.fst hxy
      refine ⟨⟨y, mem_ker.mpr hy⟩, ?_⟩
      change f.range.mkQ (b y) = f.range.mkQ a
      rw [← hx, map_add, show f.range.mkQ (f x) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩,
        zero_add]
  have hqr : q.range = r.ker := by
    ext u
    obtain ⟨⟨a, c⟩, rfl⟩ := d.range.mkQ_surjective u
    rw [mem_range, mem_ker]
    constructor
    · rintro ⟨v, hv⟩
      rw [← hv]
      obtain ⟨x, rfl⟩ := f.range.mkQ_surjective v
      change g.range.mkQ 0 = 0
      exact map_zero _
    · intro hu
      change g.range.mkQ c = 0 at hu
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hu
      refine ⟨f.range.mkQ (a - b y), ?_⟩
      change d.range.mkQ (a - b y, 0) = d.range.mkQ (a, c)
      have hzero : d.range.mkQ (b y, c) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
        ⟨(0, y), by simp [hd, hy]⟩
      have hadd : (a - b y, (0 : Y)) + (b y, c) = (a, c) := by simp
      rw [← hadd, map_add, hzero, add_zero]
  have hsur : Function.Surjective r := by
    intro u
    obtain ⟨y, rfl⟩ := g.range.mkQ_surjective u
    exact ⟨d.range.mkQ (0, y), rfl⟩
  let _ : Module.Finite k (Y ⧸ g.range) := Module.Finite.of_surjective r hsur
  have hfinite : Module.Finite k g.ker := by
    let _ : Module.Finite k δ.ker := hpδ ▸ (inferInstance : Module.Finite k p.range)
    let _ : Module.Finite k (g.ker ⧸ δ.ker) :=
      Module.Finite.of_surjective δ.quotKerEquivRange.symm.toLinearMap
        δ.quotKerEquivRange.symm.surjective
    exact Module.Finite.of_submodule_quotient δ.ker
  let _ := hfinite
  refine ⟨hfinite, inferInstance, ?_⟩
  have hdP := p.finrank_range_add_finrank_ker
  have hgδ := δ.finrank_range_add_finrank_ker
  have hfQ := q.finrank_range_add_finrank_ker
  have hdR := r.finrank_range_add_finrank_ker
  rw [hpδ, hpker.finrank_eq] at hdP
  rw [hδq] at hgδ
  rw [hqr] at hfQ
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top] at hdR
  change OMA.S_mo_350950.index d = OMA.S_mo_350950.index f + OMA.S_mo_350950.index g
  unfold OMA.S_mo_350950.index
  omega
