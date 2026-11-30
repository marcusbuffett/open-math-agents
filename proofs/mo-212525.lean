import OMAStatements.S_mo_212525

open OMA.S_mo_212525

private theorem sq_coords {n m : ℕ} (x y : CMat n m) :
    realSq (coords n m x) (coords n m y) = complexSq x y := by
  unfold realSq complexSq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [coords, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pow_two]

private theorem prox_coords {n m : ℕ} (K : Set (CMat n m)) (f : CMat n m → ℝ)
    (x y : CMat n m) :
    Prox complexSq K f x y ↔
      Prox realSq (coords n m '' K) (f ∘ (coords n m).symm) (coords n m x) (coords n m y) := by
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨Set.mem_image_of_mem _ hy, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa only [sq_coords, Function.comp_apply, Equiv.symm_apply_apply] using h z hz
  · rintro ⟨hy, h⟩
    refine ⟨(coords n m).injective.mem_set_image.mp hy, fun z hz => ?_⟩
    simpa only [sq_coords, Function.comp_apply, Equiv.symm_apply_apply] using
      h (coords n m z) (Set.mem_image_of_mem _ hz)

private theorem coords_add_sub {n m : ℕ} (x y z : CMat n m) :
    coords n m (x + y - z) = coords n m x + coords n m y - coords n m z := by
  funext i j
  ext <;> simp [coords, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

theorem OMA.solution : type_of% @OMA.S_mo_212525.main := by
  intro n m K f x y
  refine ⟨prox_coords K f x y, ?_⟩
  have hproj (a b : CMat n m) : Prox complexSq K (fun _ => 0) a b ↔
      Prox realSq (coords n m '' K) (fun _ => 0) (coords n m a) (coords n m b) :=
    prox_coords K (fun _ => 0) a b
  have hobj (a b : CMat n m) : Prox complexSq Set.univ f a b ↔
      Prox realSq Set.univ (f ∘ (coords n m).symm) (coords n m a) (coords n m b) := by
    simpa using prox_coords Set.univ f a b
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact ⟨coords n m p, coords n m q, (hobj x p).mp hp,
      by simpa only [coords_add_sub] using (hproj (p + p - x) q).mp hq,
      coords_add_sub x q p⟩
  · rintro ⟨p, q, hp, hq, hy⟩
    let P := (coords n m).symm p
    let Q := (coords n m).symm q
    have hP : coords n m P = p := (coords n m).apply_symm_apply p
    have hQ : coords n m Q = q := (coords n m).apply_symm_apply q
    refine ⟨P, Q, (hobj x P).mpr (by rwa [hP]), (hproj (P + P - x) Q).mpr ?_, ?_⟩
    · rwa [coords_add_sub, hP, hQ]
    · exact (coords n m).injective (by rwa [coords_add_sub, hP, hQ])
