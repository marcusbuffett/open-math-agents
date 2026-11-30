import OMAStatements.S_mo_403809
import Mathlib

open Tropical Filter Topology Set OMA.S_mo_403809

private theorem determine {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [Semiring S] (f : A → S)
    {F G : Tropical (WithTop A) →+* S}
    (hF : ∀ a : A, F (trop (a : WithTop A)) = f a)
    (hG : ∀ a : A, G (trop (a : WithTop A)) = f a) : F = G := by
  apply RingHom.ext
  intro x
  induction x using tropRec with
  | _ x =>
    cases x using WithTop.recTopCoe with
    | top => exact (F.map_zero).trans (G.map_zero).symm
    | coe a => exact (hF a).trans (hG a).symm

private theorem fromHom {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [Semiring S] (f : A → S)
    (F : Tropical (WithTop A) →+* S)
    (hF : ∀ a : A, F (trop (a : WithTop A)) = f a) : Admissible f := by
  refine ⟨(hF 0).symm.trans F.map_one, ?_, ?_⟩
  · intro a b
    rw [← hF, ← hF a, ← hF b, ← F.map_mul]
    rfl
  · intro a b hab
    rw [← hF a, ← hF b, ← F.map_add, trop_add_def, untrop_trop, untrop_trop,
      min_eq_left (WithTop.coe_le_coe.mpr hab)]

private def extend {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [Semiring S] (f : A → S) (hf : Admissible f) :
    Tropical (WithTop A) →+* S where
  toFun x := WithTop.recTopCoe 0 f (untrop x)
  map_one' := by change f 0 = 1; exact hf.1
  map_zero' := rfl
  map_add' x y := by
    induction x using tropRec with
    | _ x =>
      induction y using tropRec with
      | _ y =>
        cases x using WithTop.recTopCoe with
        | top =>
          rw [show trop (⊤ : WithTop A) = 0 from rfl, zero_add]
          exact (zero_add _).symm
        | coe a =>
          cases y using WithTop.recTopCoe with
          | top =>
            rw [show trop (⊤ : WithTop A) = 0 from rfl, add_zero]
            exact (add_zero _).symm
          | coe b =>
            change WithTop.recTopCoe 0 f (min (a : WithTop A) b) = f a + f b
            rcases le_total a b with h | h
            · rw [min_eq_left (WithTop.coe_le_coe.mpr h)]
              exact (hf.2.2 a b h).symm
            · rw [min_eq_right (WithTop.coe_le_coe.mpr h), add_comm]
              exact (hf.2.2 b a h).symm
  map_mul' x y := by
    induction x using tropRec with
    | _ x =>
      induction y using tropRec with
      | _ y =>
        cases x using WithTop.recTopCoe with
        | top => exact (zero_mul _).symm
        | coe a =>
          cases y using WithTop.recTopCoe with
          | top => exact (mul_zero _).symm
          | coe b => exact hf.2.1 a b

private theorem continuous_extension {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A]
    [IsOrderedAddMonoid A] [TopologicalSpace A] [OrderTopology A] [NoMaxOrder A]
    [Semiring S] [TopologicalSpace S] (f : A → S) (hf : Admissible f)
    (hcont : Continuous f) (hlim : Tendsto f atTop (𝓝 0)) :
    Continuous (fun x : WithTop A => extend f hf (trop x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  cases x using WithTop.recTopCoe with
  | coe a =>
    change Tendsto (fun x : WithTop A => extend f hf (trop x)) (𝓝 (a : WithTop A)) (𝓝 (f a))
    rw [WithTop.nhds_coe, tendsto_map'_iff]
    exact hcont.continuousAt
  | top =>
    change Tendsto (fun x : WithTop A => extend f hf (trop x)) (𝓝 ⊤) (𝓝 (0 : S))
    rw [Filter.tendsto_def]
    intro s hs
    have ht := hlim.eventually_mem hs
    obtain ⟨a, _, ha⟩ := atTop_basis_Ioi.eventually_iff.mp ht
    refine Filter.mem_of_superset (Ioi_mem_nhds (WithTop.coe_lt_top a)) ?_
    intro x hx
    cases x using WithTop.recTopCoe with
    | top =>
      change (0 : S) ∈ s
      exact mem_of_mem_nhds hs
    | coe b => exact ha (WithTop.coe_lt_coe.mp hx)

theorem OMA.solution : type_of% @OMA.S_mo_403809.main := by
  intro A S _ _ _ _ _ _ _ _ f
  constructor
  · constructor
    · intro hf
      exact ⟨extend f hf, fun _ => rfl, fun _ h => determine f h (fun _ => rfl)⟩
    · rintro ⟨F, hF, _⟩
      exact fromHom f F hF
  · constructor
    · rintro ⟨hf, hcont, hlim⟩
      exact ⟨extend f hf, ⟨fun _ => rfl, continuous_extension f hf hcont hlim⟩,
        fun _ h => determine f h.1 (fun _ => rfl)⟩
    · rintro ⟨F, ⟨hF, hcont⟩, _⟩
      refine ⟨fromHom f F hF, ?_, ?_⟩
      · simpa only [Function.comp_def, hF] using hcont.comp WithTop.continuous_coe
      · have htop := hcont.continuousAt (x := (⊤ : WithTop A))
        change Tendsto (fun x : WithTop A => F (trop x)) (𝓝 ⊤) (𝓝 (F 0)) at htop
        rw [F.map_zero] at htop
        simpa only [Function.comp_def, hF] using htop.comp WithTop.tendsto_coe_atTop
