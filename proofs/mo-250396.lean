import OMAStatements.S_mo_250396
import Mathlib

open OMA.S_mo_250396 DualNumber TrivSqZeroExt

local instance : Algebra A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ

private theorem mulEps (a : A) : a * eps = inr a.fst := by
  ext <;> simp

private theorem epsMul (a : A) : eps * a = inr a.fst := by
  rw [mul_comm, mulEps]

private def residue : A →ₗ[A] ℚ := Algebra.linearMap A ℚ

private theorem residueSurj : Function.Surjective residue :=
  fun r => ⟨inl r, rfl⟩

private theorem selfInjective : Module.Injective A A := by
  apply Module.Baer.injective
  intro I f
  rcases DualNumber.ideal_trichotomy I with rfl | rfl | rfl
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by simpa using hx
    subst x
    exact (map_zero f).symm
  · have he : (eps : A) ∈ (Ideal.span {eps} : Ideal A) := Ideal.subset_span (by simp)
    let y := f ⟨eps, he⟩
    have hy : eps * y = 0 := by
      change (eps : A) • f ⟨eps, he⟩ = 0
      rw [← map_smul]
      have h : (eps : A) • (⟨eps, he⟩ : Ideal.span {eps}) = 0 := by
        apply Subtype.ext
        exact eps_mul_eps
      rw [h, map_zero]
    have hy0 : y.fst = 0 := by
      rw [epsMul] at hy
      simpa using congrArg TrivSqZeroExt.snd hy
    let a : A := inl y.snd
    have hya : eps * a = y := by
      rw [epsMul]
      ext <;> simp [a, hy0]
    refine ⟨LinearMap.mulRight A a, ?_⟩
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    change (r * eps) * a = f ⟨r * eps, hx⟩
    rw [mul_assoc, hya]
    exact (map_smul f r (⟨eps, he⟩ : Ideal.span {eps})).symm
  · exact ⟨f.comp (Submodule.topEquiv (R := A) (M := A)).symm.toLinearMap, fun _ _ => rfl⟩

private theorem residueNotProjective : ¬ Module.Projective A ℚ := by
  intro h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property residue LinearMap.id residueSurj
  have hres : (s 1).fst = 1 := DFunLike.congr_fun hs 1
  have he : (eps : A) * s 1 = 0 := by
    have h := map_smul s (eps : A) (1 : ℚ)
    have hzero : (eps : A) • (1 : ℚ) = 0 := by
      rw [Algebra.smul_def]
      change (eps : A).fst * (1 : ℚ) = 0
      simp
    rw [hzero] at h
    change s (0 : ℚ) = eps * s 1 at h
    simpa using h.symm
  rw [epsMul, hres] at he
  have hbad := congrArg TrivSqZeroExt.snd he
  norm_num at hbad

private def scaling : Derivation ℚ A A :=
  Derivation.mk' ((inrHom ℚ ℚ).comp (sndHom ℚ ℚ)) (by
    intro a b
    ext <;> simp [smul_eq_mul, mul_comm, add_comm])

theorem OMA.solution : type_of% @OMA.S_mo_250396.main := by
  refine ⟨inferInstance, ?_, selfInjective, ?_, ?_, residueNotProjective, ?_, ?_⟩
  · let f := (inlAlgHom ℚ ℚ ℚ).toLinearMap.coprod (inrHom ℚ ℚ)
    apply Module.Finite.of_surjective f
    intro a
    exact ⟨(a.fst, a.snd), inl_fst_add_inr_snd_eq a⟩
  · intro h
    let := h
    have hz : (eps : A) = 0 := isNilpotent_iff_eq_zero.mp DualNumber.isNilpotent_eps
    have hbad := congrArg TrivSqZeroExt.snd hz
    norm_num at hbad
  · exact Module.Finite.of_surjective residue residueSurj
  · refine ⟨scaling, fun h => ?_⟩
    have he := congrArg (fun d : Derivation ℚ A A => (d eps).snd) h
    norm_num [scaling, Derivation.mk'] at he
  · intro d a
    have he := d.leibniz (eps : A) eps
    rw [eps_mul_eps, map_zero, smul_eq_mul, epsMul] at he
    have hs := congrArg TrivSqZeroExt.snd he
    simp only [snd_zero, snd_add, snd_inr] at hs
    have hd : (d eps).fst = 0 := by linarith
    rw [← inl_fst_add_inr_snd_eq a, inr_eq_smul_eps, map_add, d.map_smul]
    change (d (algebraMap ℚ A a.fst) + a.snd • d eps).fst = 0
    simp [d.map_algebraMap, hd]
