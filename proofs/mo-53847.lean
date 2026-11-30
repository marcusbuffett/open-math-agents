import OMAStatements.S_mo_53847

open OMA.S_mo_53847
open scoped BigOperators

open TopologicalSpace

private theorem too_large {T : Type*} [MetricSpace T] [SeparableSpace T] (r : T) (V : Set T) :
    ¬ ActsFaithfully (S := Set (ℕ → ℝ)) r V := by
  let : Nonempty T := ⟨r⟩
  obtain ⟨d, hd⟩ := exists_dense_seq T
  have hencode : Function.Injective (fun x : T => fun n => dist x (d n)) := by
    intro x y h
    have heq : (fun z : T => dist x z) = fun z => dist y z :=
      hd.equalizer (by fun_prop) (by fun_prop) h
    exact dist_eq_zero.mp (by simpa using (congrFun heq y))
  intro ⟨F, hF, _⟩
  let enc : Set (ℕ → ℝ) → (ℕ → ℝ) :=
    fun a k => dist (F a (d (Nat.pairEquiv.symm k).1)) (d (Nat.pairEquiv.symm k).2)
  apply Function.cantor_injective enc
  intro a b hab
  apply hF
  apply ContinuousMap.coe_injective
  apply hd.equalizer (F a).continuous (F b).continuous
  funext n
  apply hencode
  funext m
  simpa [enc] using congrFun hab (Nat.pairEquiv (n, m))

private def onAxes {A : Type*} [Fintype A] [DecidableEq A]
    (f : A → A) (v : A → ℝ) (b : A) : ℝ :=
  ∑ a, if f a = b then v a else 0

private theorem onAxes_single {A : Type*} [Fintype A] [DecidableEq A]
    (f : A → A) (a : A) (t : ℝ) :
    onAxes f (Pi.single a t) = Pi.single (f a) t := by
  ext b
  rw [onAxes, Finset.sum_eq_single a]
  · by_cases h : f a = b <;> simp [h]
  · intro c _ hc
    simp [Pi.single_eq_of_ne hc]
  · simp

private def starMap {A : Type*} [Fintype A] [DecidableEq A] (f : A → A) :
    C(UnitStar A, UnitStar A) where
  toFun v := ⟨onAxes f v.val, by
    obtain ⟨a, t, ht, h⟩ := v.property
    exact ⟨f a, t, ht, h ▸ onAxes_single f a t⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro b
    apply continuous_finsetSum
    intro a _
    by_cases h : f a = b
    · simpa [h, Function.comp_def] using (continuous_apply a).comp
        (continuous_subtype_val : Continuous (Subtype.val : UnitStar A → (A → ℝ)))
    · simp [h, continuous_const]

theorem OMA.solution : type_of% @OMA.S_mo_53847.main := by
  refine ⟨fun _ _ _ => too_large, ?_⟩
  intro S _ _ _
  let A := WithOne S
  let r : UnitStar A := ⟨0, 1, 0, by norm_num, by simp⟩
  let F : S → C(UnitStar A, UnitStar A) :=
    fun s => starMap (fun a : A => (s : A) * a)
  refine ⟨r, rfl, F, ?_, ?_, ?_⟩
  · intro s t h
    let v : UnitStar A := ⟨Pi.single 1 1, 1, 1, by norm_num, rfl⟩
    have hv := congrArg (fun g : C(UnitStar A, UnitStar A) => (g v).val) h
    change onAxes (fun a : A => (s : A) * a) (Pi.single 1 1) =
      onAxes (fun a : A => (t : A) * a) (Pi.single 1 1) at hv
    simp only [onAxes_single, mul_one] at hv
    by_contra hst
    have ht : (s : A) ≠ (t : A) := by simpa using hst
    have := congrFun hv (s : A)
    simp [Pi.single_eq_of_ne ht] at this
  · intro s t
    apply ContinuousMap.ext
    intro v
    apply Subtype.ext
    obtain ⟨a, b, _, hv⟩ := v.property
    change onAxes (fun x : A => ((s * t : S) : A) * x) v.val =
      onAxes (fun x : A => (s : A) * x) (onAxes (fun x : A => (t : A) * x) v.val)
    rw [hv, onAxes_single, onAxes_single, onAxes_single, WithOne.coe_mul, mul_assoc]
  · intro s
    constructor
    · apply Subtype.ext
      change onAxes (fun a : A => (s : A) * a) 0 = 0
      ext b
      simp [onAxes]
    · intro v hv
      change StarVertex v.val at hv
      change StarVertex (onAxes (fun a : A => (s : A) * a) v.val)
      rcases hv with hv | ⟨a, ha⟩
      · left
        rw [hv]
        ext b
        simp [onAxes]
      · right
        exact ⟨_, ha ▸ onAxes_single _ a 1⟩
