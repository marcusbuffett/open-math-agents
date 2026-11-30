import OMAStatements.S_mo_310648

open Set Filter Topology OMA.S_mo_310648
open scoped BigOperators

private noncomputable def removeCoord {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : Bounds (V × ℝ)) : Bounds V := by
  classical
  let c := fun b : (V × ℝ →ₗ[ℝ] ℝ) × ℝ => b.1 (0, 1)
  let l := fun b : (V × ℝ →ₗ[ℝ] ℝ) × ℝ => b.1.comp (LinearMap.inl ℝ V ℝ)
  exact ((B.filter (fun b => c b = 0)).image (fun b => (l b, b.2))) ∪
    (((B.filter (fun b => c b < 0)) ×ˢ (B.filter (fun b => 0 < c b))).image
      (fun p => ((-c p.1) • l p.2 + c p.2 • l p.1, (-c p.1) * p.2.2 + c p.2 * p.1.2)))

private theorem removeCoord_spec {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : Bounds (V × ℝ)) (x : V) :
    x ∈ feasible (removeCoord B) ↔ ∃ t : ℝ, (x, t) ∈ feasible B := by
  classical
  let c := fun b : (V × ℝ →ₗ[ℝ] ℝ) × ℝ => b.1 (0, 1)
  let l := fun b : (V × ℝ →ₗ[ℝ] ℝ) × ℝ => b.1.comp (LinearMap.inl ℝ V ℝ)
  have split (b : (V × ℝ →ₗ[ℝ] ℝ) × ℝ) (t : ℝ) : b.1 (x,t) = l b x + c b * t := by
    have he : (x,t) = (x,0) + t • ((0 : V), (1 : ℝ)) := by ext <;> simp
    rw [he, map_add, map_smul]
    change l b x + t * c b = l b x + c b * t
    rw [mul_comm t]
  let lo := (B.filter (fun b => c b < 0)).image (fun b => (b.2 - l b x) / c b)
  let hi := (B.filter (fun b => 0 < c b)).image (fun b => (b.2 - l b x) / c b)
  constructor
  · intro hx
    have hzero (b) (hb : b ∈ B) (hc : c b = 0) : l b x ≤ b.2 :=
      hx _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hc⟩, rfl⟩))
    have hpair (a) (ha : a ∈ B) (ha' : c a < 0) (b) (hb : b ∈ B) (hb' : 0 < c b) :
        (a.2 - l a x) / c a ≤ (b.2 - l b x) / c b := by
      have hp := hx _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(a,b), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨ha, ha'⟩, Finset.mem_filter.mpr ⟨hb, hb'⟩⟩, rfl⟩))
      change (-c a) * l b x + c b * l a x ≤ (-c a) * b.2 + c b * a.2 at hp
      have he : (a.2 - l a x) / c a = (l a x - a.2) / (-c a) := by
        rw [div_neg_eq_neg_div, ← neg_div, neg_sub]
      rw [he, div_le_div_iff₀ (neg_pos.mpr ha') hb']
      linarith
    have hcmp (u) (hu : u ∈ lo) (v) (hv : v ∈ hi) : u ≤ v := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact hpair a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2 b
        (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
    obtain ⟨t, htlo, hthi⟩ : ∃ t : ℝ, (∀ u ∈ lo, u ≤ t) ∧ (∀ v ∈ hi, t ≤ v) := by
      by_cases hlo : lo.Nonempty
      · exact ⟨lo.max' hlo, fun _ hu => Finset.le_max' _ _ hu,
          fun v hv => hcmp _ (Finset.max'_mem _ _) v hv⟩
      · by_cases hhi : hi.Nonempty
        · exact ⟨hi.min' hhi, fun u hu => (hlo ⟨u, hu⟩).elim,
            fun v hv => Finset.min'_le _ _ hv⟩
        · exact ⟨0, fun u hu => (hlo ⟨u, hu⟩).elim, fun v hv => (hhi ⟨v, hv⟩).elim⟩
    refine ⟨t, fun b hb => ?_⟩
    rw [split]
    rcases lt_trichotomy (c b) 0 with hc | hc | hc
    · have ht := htlo _ (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hc⟩, rfl⟩)
      have := (div_le_iff_of_neg hc).mp ht
      linarith
    · simpa [hc] using hzero b hb hc
    · have ht := hthi _ (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hc⟩, rfl⟩)
      have := (le_div_iff₀ hc).mp ht
      linarith
  · rintro ⟨t, ht⟩ b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
      have h := ht a ha
      change c a = 0 at hc
      rw [split, hc, zero_mul, add_zero] at h
      exact h
    · obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
      obtain ⟨hu, hcu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv, hcv⟩ := Finset.mem_filter.mp hv
      have hl := ht u hu
      have hh := ht v hv
      rw [split] at hl hh
      have h1 := mul_le_mul_of_nonneg_left hl hcv.le
      have h2 := mul_le_mul_of_nonneg_left hh (neg_pos.mpr hcu).le
      change (-c u) * l v x + c v * l u x ≤ (-c u) * v.2 + c v * u.2
      nlinarith only [h1, h2]

private theorem projectBounds {V : Type} [AddCommGroup V] [Module ℝ V] :
    ∀ n (B : Bounds (V × (Fin n → ℝ))), ∃ A : Bounds V,
      ∀ x, x ∈ feasible A ↔ ∃ l : Fin n → ℝ, (x,l) ∈ feasible B := by
  classical
  intro n
  induction n with
  | zero =>
    intro B
    let e : V →ₗ[ℝ] V × (Fin 0 → ℝ) := LinearMap.inl ℝ _ _
    refine ⟨B.image (fun b => (b.1.comp e, b.2)), fun x => ?_⟩
    constructor
    · intro hx
      refine ⟨0, fun b hb => ?_⟩
      exact hx _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    · rintro ⟨l, hl⟩ _ hb
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
      have he : l = 0 := Subsingleton.elim _ _
      subst l
      exact hl b hb'
  | succ n ih =>
    intro B
    let p : ((V × (Fin n → ℝ)) × ℝ) →ₗ[ℝ] V × (Fin (n + 1) → ℝ) :=
      ((LinearMap.fst ℝ V _).comp (LinearMap.fst ℝ _ ℝ)).prod
        ((Fin.consLinearEquiv ℝ (fun _ : Fin (n + 1) => ℝ)).toLinearMap.comp
          ((LinearMap.snd ℝ _ ℝ).prod ((LinearMap.snd ℝ V _).comp (LinearMap.fst ℝ _ ℝ))))
    let C := B.image (fun b => (b.1.comp p, b.2))
    have hC (x : V) (l : Fin n → ℝ) (t : ℝ) :
        ((x, l), t) ∈ feasible C ↔ (x, Fin.cons t l) ∈ feasible B := by
      constructor
      · intro h b hb
        exact h _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
      · intro h b hb
        obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
        exact h _ hb'
    obtain ⟨A, hA⟩ := ih (removeCoord C)
    refine ⟨A, fun x => ?_⟩
    simp only [hA, removeCoord_spec, hC]
    constructor
    · rintro ⟨l,t,h⟩
      exact ⟨Fin.cons t l, h⟩
    · rintro ⟨l,hl⟩
      exact ⟨Fin.tail l, l 0, by simpa using hl⟩

private theorem vertex {d : ℕ} (T : Bounds (Fin d → ℝ)) (x : Fin d → ℝ) :
    x ∈ (feasible T).extremePoints ℝ ↔
      x ∈ feasible T ∧ ∃ A ⊆ T, tight A = {x} := by
  classical
  rw [mem_extremePoints_iff_left]
  constructor
  · rintro ⟨hx,hseg⟩
    let A := T.filter (fun b => b.1 x = b.2)
    refine ⟨hx, A, Finset.filter_subset _ _, ?_⟩
    ext y
    constructor
    · intro hy
      by_contra hneq
      have hlin (b : ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ) (t : ℝ) :
          b.1 (x + t • (y - x)) = b.1 x + t * (b.1 y - b.1 x) := by simp
      have he (b) (hb : b ∈ T) :
          ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), b.1 (x + t • (y-x)) ≤ b.2 ∧
            b.1 (x + (-t) • (y-x)) ≤ b.2 := by
        by_cases hb' : b.1 x = b.2
        · have hyb := hy b (Finset.mem_filter.mpr ⟨hb, hb'⟩)
          exact Filter.Eventually.of_forall (by intro t; simp [hlin, hb', hyb])
        · have hlt : b.1 x < b.2 := lt_of_le_of_ne (hx b hb) hb'
          have h₁ : Continuous (fun t : ℝ => b.1 x + t * (b.1 y - b.1 x)) := by fun_prop
          have h₂ : Continuous (fun t : ℝ => b.1 x + (-t) * (b.1 y - b.1 x)) := by fun_prop
          have hc : ContinuousAt (fun _ : ℝ => b.2) 0 := continuousAt_const
          have h₁' := (h₁.continuousAt (x := (0 : ℝ))).eventually_lt hc (by simpa using hlt)
          have h₂' := (h₂.continuousAt (x := (0 : ℝ))).eventually_lt hc (by simpa using hlt)
          exact (h₁'.and h₂').mono (fun t h => ⟨by simpa [hlin] using h.1.le,
            by simpa [hlin] using h.2.le⟩)
      have hef : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ b ∈ T,
          b.1 (x + t • (y-x)) ≤ b.2 ∧ b.1 (x + (-t) • (y-x)) ≤ b.2 :=
        (Filter.eventually_all_finset T).mpr he
      have hs : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 := self_mem_nhdsWithin
      obtain ⟨t, ht, htest⟩ := (hs.and (hef.filter_mono nhdsWithin_le_nhds)).exists
      have hpos : t ≠ 0 := (show 0 < t from ht).ne'
      let u := x + t • (y-x)
      let v := x + (-t) • (y-x)
      have hmid : x ∈ openSegment ℝ u v := by
        refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
        dsimp [u,v]
        module
      have hxu := hseg u (fun b hb => (htest b hb).1) v (fun b hb => (htest b hb).2) hmid
      have hxy : y = x := by
        have hn : t • (y-x) = 0 := by
          change x + t • (y-x) = x at hxu
          exact add_left_cancel (hxu.trans (add_zero x).symm)
        exact sub_eq_zero.mp ((smul_eq_zero.mp hn).resolve_left hpos)
      exact hneq hxy
    · rintro rfl b hb
      exact (Finset.mem_filter.mp hb).2
  · rintro ⟨hx, A, hAT, hA⟩
    refine ⟨hx, fun y hy z hz h => ?_⟩
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := h
    have hyA : y ∈ tight A := by
      intro p hp
      have he : p.1 (a • y + b • z) = p.2 := by
        have : a • y + b • z ∈ tight A := by rw [hA]; rfl
        exact this p hp
      simp only [map_add, map_smul, smul_eq_mul] at he
      have hy' := hy p (hAT hp)
      have hz' := hz p (hAT hp)
      by_contra hn
      have hh : p.1 y < p.2 := lt_of_le_of_ne hy' hn
      nlinarith [mul_lt_mul_of_pos_left hh ha, mul_le_mul_of_nonneg_left hz' hb.le,
        congrArg (fun t : ℝ => t * p.2) hab]
    rw [hA] at hyA
    exact hyA

theorem OMA.solution : type_of% @OMA.S_mo_310648.main := by
  classical
  intro d k a y _ _
  let V := Fin d → ℝ
  let U := Fin k → ℝ
  let coord (i : Fin d) : V →ₗ[ℝ] ℝ := LinearMap.proj i
  let coef (j : Fin k) : U →ₗ[ℝ] ℝ := LinearMap.proj j
  let q (i : Fin d) : (V × U) →ₗ[ℝ] ℝ :=
    ((coord i).comp (LinearMap.fst ℝ V U)) -
      ((∑ j, (a j i - y i) • coef j).comp (LinearMap.snd ℝ V U))
  let P : Bounds (V × U) :=
    (Finset.univ.image (fun j => (-(coef j).comp (LinearMap.snd ℝ V U), 0))) ∪
    (Finset.univ.image (fun i => (q i, y i)) ∪ Finset.univ.image (fun i => (-q i, -y i)))
  have hq (z : V) (l : U) (i : Fin d) :
      q i (z, l) = z i - ∑ j, l j * (a j i - y i) := by
    simp only [q, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    change z i - (∑ j, (a j i - y i) * l j) = _
    simp only [mul_comm (a _ _ - y _)]
  have hP (z : V) (l : U) : (z,l) ∈ feasible P ↔
      (∀ j, 0 ≤ l j) ∧ z = y + ∑ j, l j • (a j - y) := by
    constructor
    · intro hz
      refine ⟨fun j => ?_, funext fun i => ?_⟩
      · have h := hz _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
        change -l j ≤ 0 at h
        linarith
      · have h₁ := hz _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
        have h₂ := hz _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
        change q i (z,l) ≤ y i at h₁
        change -q i (z,l) ≤ -y i at h₂
        rw [hq] at h₁ h₂
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        linarith
    · rintro ⟨hn, hval⟩ b hb
      have he (i : Fin d) : q i (z,l) = y i := by
        rw [hq]
        have hi := congrFun hval i
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hi
        linarith
      rcases Finset.mem_union.mp hb with hb | hb
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        change -l j ≤ 0
        linarith [hn j]
      · rcases Finset.mem_union.mp hb with hb | hb
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
          exact (he i).le
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
          change -q i (z,l) ≤ -y i
          rw [he]
  obtain ⟨B, hB⟩ := projectBounds k P
  have hBC : feasible B = translatedCone a y := by
    ext z
    rw [hB]
    change (∃ l, (z,l) ∈ feasible P) ↔ ∃ l : Fin k → ℝ, (∀ j, 0 ≤ l j) ∧ z = y + ∑ j, l j • (a j - y)
    exact exists_congr (fun l => hP z l)
  let BΔ : Bounds V :=
    insert (∑ i, coord i, 1) (Finset.univ.image (fun i => (-coord i, 0)))
  have hΔ : feasible BΔ = simplex d := by
    ext x
    constructor
    · intro hx
      change (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1
      refine ⟨fun i => ?_, ?_⟩
      · have h := hx _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        change -x i ≤ 0 at h
        linarith
      · have h := hx _ (Finset.mem_insert_self _ _)
        change (∑ i, coord i) x ≤ 1 at h
        rw [LinearMap.sum_apply] at h
        exact h
    · rintro ⟨hn,hs⟩ p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · change (∑ i, coord i) x ≤ 1
        rw [LinearMap.sum_apply]
        exact hs
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        change -x i ≤ 0
        linarith [hn i]
  let T := BΔ ∪ B
  refine ⟨B, T, hBC, ?_, vertex T, ?_⟩
  · rw [← hΔ, ← hBC]
    ext z
    constructor
    · intro hz
      exact ⟨fun b hb => hz _ (Finset.mem_union_left _ hb),
        fun b hb => hz _ (Finset.mem_union_right _ hb)⟩
    · rintro ⟨hz,hw⟩ b hb
      exact (Finset.mem_union.mp hb).elim (hz b) (hw b)
  · let F (A : Bounds V) : Set V := if (tight A).Subsingleton then tight A else ∅
    have hF (A : Bounds V) : (F A).Finite := by
      dsimp [F]
      split_ifs with h
      · exact h.finite
      · exact finite_empty
    refine ((T.powerset.finite_toSet).biUnion (fun A _ => hF A)).subset ?_
    intro x hx
    obtain ⟨_, A, hAT, hA⟩ := (vertex T x).mp hx
    exact mem_biUnion (Finset.mem_powerset.mpr hAT) (by simp [F, hA])
