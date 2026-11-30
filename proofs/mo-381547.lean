import OMAStatements.S_mo_381547
import Mathlib

open OMA.S_mo_381547

open WithLp

private theorem distProduct {F B : Type} [MetricSpace F] [MetricSpace B]
    (p q : ProductSpace F B) :
    dist p q = √(dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) := by
  have h : (2 : ENNReal).toReal = 2 := by norm_num
  rw [WithLp.prod_dist_eq_add (by rw [h]; norm_num), h, Real.rpow_two, Real.rpow_two,
    ← Real.sqrt_eq_rpow]

private theorem dsq {F B : Type} [MetricSpace F] [MetricSpace B]
    (p q : ProductSpace F B) :
    dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 := by
  rw [distProduct, Real.sq_sqrt (by positivity)]

theorem OMA.solution : type_of% @OMA.S_mo_381547.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro F B _ _ hF hB u
    constructor
    · intro hu
      let f₀ : F := Classical.choice hF
      let b₀ : B := Classical.choice hB
      let a (x : F) : F := (u (toLp 2 (x, b₀))).fst
      let b (y : B) : B := (u (toLp 2 (f₀, y))).snd
      have hb (p : ProductSpace F B) : (u p).snd = b p.snd :=
        (hu p (toLp 2 (f₀, p.snd))).mpr rfl
      have bd₀ (x y : B) : dist (b x) (b y) ≤ dist x y := by
        let p : ProductSpace F B := toLp 2 (f₀, x)
        let q : ProductSpace F B := toLp 2 (f₀, y)
        have hh := (dsq (u p) (u q)).symm.trans
          ((congrArg (· ^ 2) (u.dist_eq p q)).trans (dsq p q))
        change dist (u p).fst (u q).fst ^ 2 + dist (b x) (b y) ^ 2 =
          dist f₀ f₀ ^ 2 + dist x y ^ 2 at hh
        rw [dist_self] at hh
        nlinarith [sq_nonneg (dist (u p).fst (u q).fst),
          dist_nonneg (x := b x) (y := b y), dist_nonneg (x := x) (y := y)]
      have bd (x y : B) : dist (b x) (b y) = dist x y := by
        apply le_antisymm (bd₀ x y)
        let p : ProductSpace F B := u.symm (toLp 2 (f₀, b x))
        let q : ProductSpace F B := u.symm (toLp 2 (f₀, b y))
        have px : p.snd = x := (hu p (toLp 2 (f₀, x))).mp (by simp [p, b])
        have qy : q.snd = y := (hu q (toLp 2 (f₀, y))).mp (by simp [q, b])
        have hh := (dsq (u p) (u q)).symm.trans
          ((congrArg (· ^ 2) (u.dist_eq p q)).trans (dsq p q))
        rw [show u p = toLp 2 (f₀, b x) by simp [p],
          show u q = toLp 2 (f₀, b y) by simp [q], px, qy] at hh
        change dist f₀ f₀ ^ 2 + dist (b x) (b y) ^ 2 =
          dist p.fst q.fst ^ 2 + dist x y ^ 2 at hh
        rw [dist_self] at hh
        nlinarith [sq_nonneg (dist p.fst q.fst),
          dist_nonneg (x := b x) (y := b y), dist_nonneg (x := x) (y := y)]
      have ha (p : ProductSpace F B) : (u p).fst = a p.fst := by
        let q : ProductSpace F B := toLp 2 (p.fst, b₀)
        have hh := (dsq (u p) (u q)).symm.trans
          ((congrArg (· ^ 2) (u.dist_eq p q)).trans (dsq p q))
        rw [hb p, hb q, bd] at hh
        change dist (u p).fst (a p.fst) ^ 2 + dist p.snd b₀ ^ 2 =
          dist p.fst p.fst ^ 2 + dist p.snd b₀ ^ 2 at hh
        rw [dist_self] at hh
        exact dist_eq_zero.mp (by nlinarith)
      have ad (x y : F) : dist (a x) (a y) = dist x y := by
        let p : ProductSpace F B := toLp 2 (x, b₀)
        let q : ProductSpace F B := toLp 2 (y, b₀)
        have hh := (dsq (u p) (u q)).symm.trans
          ((congrArg (· ^ 2) (u.dist_eq p q)).trans (dsq p q))
        rw [hb p, hb q] at hh
        change dist (a x) (a y) ^ 2 + dist (b b₀) (b b₀) ^ 2 =
          dist x y ^ 2 + dist b₀ b₀ ^ 2 at hh
        rw [dist_self, dist_self] at hh
        nlinarith [dist_nonneg (x := a x) (y := a y), dist_nonneg (x := x) (y := y)]
      have ia : Isometry a := Isometry.of_dist_eq ad
      have ib : Isometry b := Isometry.of_dist_eq bd
      have sa : Function.Surjective a := by
        intro x
        obtain ⟨p, hp⟩ := u.surjective (toLp 2 (x, b₀))
        exact ⟨p.fst, (ha p).symm.trans (congrArg WithLp.fst hp)⟩
      have sb : Function.Surjective b := by
        intro y
        obtain ⟨p, hp⟩ := u.surjective (toLp 2 (f₀, y))
        exact ⟨p.snd, (hb p).symm.trans (congrArg WithLp.snd hp)⟩
      let fa : F ≃ᵢ F := ⟨Equiv.ofBijective a ⟨ia.injective, sa⟩, ia⟩
      let fb : B ≃ᵢ B := ⟨Equiv.ofBijective b ⟨ib.injective, sb⟩, ib⟩
      have hs : Splits u (fa, fb) := by
        intro p
        apply (WithLp.equiv 2 (F × B)).injective
        exact Prod.ext (ha p) (hb p)
      refine ⟨(fa, fb), hs, ?_⟩
      rintro ⟨fa', fb'⟩ hs'
      apply Prod.ext
      · ext x
        have h := (hs' (toLp 2 (x, b₀))).symm.trans (hs (toLp 2 (x, b₀)))
        exact congrArg WithLp.fst h
      · ext y
        have h := (hs' (toLp 2 (f₀, y))).symm.trans (hs (toLp 2 (f₀, y)))
        exact congrArg WithLp.snd h
    · rintro ⟨ab, hab, _⟩ p q
      rw [hab p, hab q]
      exact ab.2.injective.eq_iff
  · intro F B _ _ ab
    let e := (WithLp.equiv 2 (F × B)).trans
      ((ab.1.toEquiv.prodCongr ab.2.toEquiv).trans (WithLp.equiv 2 (F × B)).symm)
    refine ⟨⟨e, Isometry.of_dist_eq ?_⟩, fun _ => rfl⟩
    intro p q
    rw [distProduct, distProduct]
    congr 1
    change dist (ab.1 p.fst) (ab.1 q.fst) ^ 2 + dist (ab.2 p.snd) (ab.2 q.snd) ^ 2 =
      dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2
    rw [ab.1.dist_eq, ab.2.dist_eq]
  · refine ⟨IsometryEquiv.withLpProdComm 2 ℝ ℝ, ?_⟩
    intro h
    have he := (h (toLp 2 (0, 0)) (toLp 2 (1, 0))).mpr rfl
    exact zero_ne_one (show (0 : ℝ) = 1 from he)
