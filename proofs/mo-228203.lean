import OMAStatements.S_mo_228203

open OMA.S_mo_228203 MeasureTheory ProbabilityTheory
open scoped unitInterval ProbabilityTheory

private def bit (b : Bool) : I := if b then 1 else 0
private noncomputable def parity (p : Inputs) : I := if p.1.1 = p.1.2 then 0 else 1
private noncomputable def fair : I := ⟨1 / 2, by norm_num, by norm_num⟩
private theorem symm_fair : unitInterval.symm fair = fair := by
  apply Subtype.ext
  norm_num [fair, unitInterval.symm]

private noncomputable def coin : Measure Bool := bernoulliMeasure true false fair

private instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

private theorem coin_xor (a : Bool) : coin.map (Bool.xor a) = coin := by
  classical
  cases a
  · have e : Bool.xor false = id := by funext b; cases b <;> rfl
    rw [e, Measure.map_id]
  · ext s hs
    rw [Measure.map_apply (measurable_of_countable _) hs]
    rw [coin, bernoulliMeasure_apply _ hs,
      bernoulliMeasure_apply _ ((measurable_of_countable (Bool.xor true)) hs)]
    have ht : true ∈ Bool.xor true ⁻¹' s ↔ false ∈ s := Iff.rfl
    have hf : false ∈ Bool.xor true ⁻¹' s ↔ true ∈ s := Iff.rfl
    simp only [ht, hf, symm_fair]
    by_cases h₁ : true ∈ s <;> by_cases h₂ : false ∈ s <;> simp [h₁, h₂]

private instance : DiscreteMeasurableSpace Bool := ⟨fun _ => trivial⟩

private abbrev Block := Fresh → Bool
private abbrev Samples := Bool → Block
private noncomputable def blockLaw : Measure Block := Measure.infinitePi fun _ => coin
private instance : IsProbabilityMeasure blockLaw := by unfold blockLaw; infer_instance
private noncomputable def law : Measure Samples := Measure.infinitePi fun _ => blockLaw
private instance : IsProbabilityMeasure law := by unfold law; infer_instance

private def head : Fin 3 → Fresh := fun j => ((false, j.val), false)
private def pick : Index → Bool × Fresh
  | .inl j => (false, head j)
  | .inr j => (true, j)
private def X (j : Index) (ω : Samples) : I := bit (ω (pick j).1 (pick j).2)
private def maskBlock (a b : Block) (j : Fresh) : Bool :=
  if j.2 then b j else (a (head (if j.1.1 then 1 else 0))).xor (b j)

private theorem maskBlock_law (a : Block) : blockLaw.map (maskBlock a) = blockLaw := by
  let f (j : Fresh) (b : Bool) := if j.2 then b else (a (head (if j.1.1 then 1 else 0))).xor b
  change (Measure.infinitePi fun _ : Fresh => coin).map (fun b j => f j (b j)) = _
  rw [Measure.infinitePi_map_pi (f := f) _ (fun _ => measurable_of_countable _)]
  unfold blockLaw
  congr 1
  funext j
  dsimp [f]
  split
  · simp
  · exact coin_xor _

private theorem hfbit : Measurable bit := measurable_of_countable _
private theorem hfparity : Measurable parity := by
  unfold parity
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop))
    measurable_const measurable_const

private theorem split_law :
    MeasurePreserving (fun ω : Samples => (ω false, ω true)) law (blockLaw.prod blockLaw) :=
  ⟨by fun_prop, Measure.infinitePi_map_eval_prod (by decide : false ≠ true)⟩

private theorem transformed :
    MeasurePreserving (fun ω : Samples => (ω false, maskBlock (ω false) (ω true)))
      law (blockLaw.prod blockLaw) := by
  have hmaskBlock : Measurable (fun (p : Block × Block) => maskBlock p.1 p.2) := by
    apply measurable_pi_lambda
    intro j
    unfold maskBlock
    split
    · fun_prop
    · exact (measurable_of_countable (fun p : Bool × Bool => p.1.xor p.2)).comp
        (show Measurable (fun p : Block × Block =>
          (p.1 (head (if j.1.1 then 1 else 0)), p.2 j)) by fun_prop)
  exact ((MeasurePreserving.id blockLaw).skew_product hmaskBlock
      (Filter.Eventually.of_forall maskBlock_law)).comp split_law

private theorem bit_parity (a b : Bool) (c : I) :
    parity ((bit a, bit b), c) = bit (a.xor b) := by
  cases a <;> cases b <;> simp [parity, bit]

private theorem output_eq (ω : Samples) :
    output parity X ω = fun p => bit (maskBlock (ω false) (ω true) (p, false)) := by
  funext p
  rcases p with ⟨i, n⟩
  cases i
  · cases ha : ω false (head 0) <;> cases hb : ω true ((false, n), false) <;>
      simp [X, pick, output, replicate, parity, maskBlock, bit, ha, hb]
  · cases ha : ω false (head 1) <;> cases hb : ω true ((true, n), false) <;>
      simp [X, pick, output, replicate, parity, maskBlock, bit, ha, hb]

theorem OMA.solution : type_of% @OMA.S_mo_228203.main := by
  classical
  have mx (j : Index) : Measurable (X j) := hfbit.comp (by fun_prop)
  have hraw : iIndepFun (fun (i : Bool × Fresh) (ω : Samples) => ω i.1 i.2) law := by
    exact iIndepFun_uncurry_infinitePi' (fun (_ : Bool) (_ : Fresh) => coin)
      (X := fun _ _ b => b) (by fun_prop)
  have hpick : Function.Injective pick := by
    intro j k
    cases j <;> cases k <;> simp [pick, head, Fin.ext_iff]
  have hx : iIndepFun X law := (hraw.precomp hpick).comp (fun _ => bit) (fun _ => hfbit)
  have hsame (j k : Index) : law.map (X j) = law.map (X k) := by
    have h (i : Index) : law.map (X i) = coin.map bit := by
      change law.map (bit ∘ (fun b : Block => b (pick i).2) ∘
        (fun ω : Samples => ω (pick i).1)) = _
      rw [← Measure.map_map hfbit (by fun_prop)]
      rw [← Measure.map_map (by fun_prop : Measurable fun b : Block => b (pick i).2)
        (by fun_prop : Measurable fun ω : Samples => ω (pick i).1)]
      rw [show law.map (fun ω => ω (pick i).1) = blockLaw from Measure.infinitePi_map_eval _ _]
      rw [show blockLaw.map (fun b => b (pick i).2) = coin from Measure.infinitePi_map_eval _ _]
    rw [h j, h k]
  let Y := output parity X
  let P : Block → Replicate → I := fun b p => bit (b (p, false))
  have mP : Measurable P := measurable_pi_lambda _ fun _ => hfbit.comp (by fun_prop)
  have my : Measurable Y := by
    have h : Y = P ∘ Prod.snd ∘ (fun ω : Samples => (ω false, maskBlock (ω false) (ω true))) :=
      funext output_eq
    rw [h]
    exact mP.comp (measurable_snd.comp transformed.measurable)
  have hyp (p : Replicate) : Measurable (fun ω => Y ω p) := (measurable_pi_apply p).comp my
  have hYlaw : law.map Y = blockLaw.map P := by
    change law.map (output parity X) = _
    simp_rw [show output parity X = P ∘ Prod.snd ∘
        (fun ω : Samples => (ω false, maskBlock (ω false) (ω true))) from funext output_eq]
    rw [← Measure.map_map mP (measurable_snd.comp transformed.measurable),
      ← Measure.map_map measurable_snd transformed.measurable, transformed.map_eq,
      Measure.map_snd_prod]
    simp
  have hy : iIndepFun (fun p ω => Y ω p) law := by
    have h : iIndepFun (fun (p : Replicate) b => P b p) blockLaw :=
      (iIndepFun_infinitePi (X := fun (_ : Fresh) (b : Bool) => bit b)
        (fun _ => hfbit)).precomp (fun _ _ h => congrArg Prod.fst h)
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hyp, hYlaw]
    have hp' (i : Replicate) : Measurable (fun b => P b i) := (measurable_pi_apply i).comp mP
    rw [h.map_fun_eq_infinitePi_map hp']
    congr 1
    funext p
    change blockLaw.map ((fun p' : Replicate → I => p' p) ∘ P) =
      law.map ((fun p' : Replicate → I => p' p) ∘ Y)
    rw [← Measure.map_map (measurable_pi_apply p) mP,
      ← Measure.map_map (measurable_pi_apply p) my, hYlaw]
  refine ⟨Samples, inferInstance, inferInstance, law, inferInstance, X, parity,
    mx, hfparity, hx, hsame, hy, my, ?_⟩
  intro hc
  let Z : Samples → I := parity ∘ original X
  let A : Samples → I × I := Prod.fst ∘ original X
  let event := Z ⁻¹' ({1} : Set I)
  have mA : Measurable A := (mx (.inl 0)).prodMk (mx (.inl 1))
  have mZ : Measurable Z := hfparity.comp (mA.prodMk (mx (.inl 2)))
  have hcase : A ⁻¹' {p : I × I | p.1 ≠ p.2} = event := by
    ext ω
    simp [event, Z, A, parity]
  have hset : MeasurableSet ({p : I × I | p.1 ≠ p.2} : Set (I × I)) :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hf := (condIndepFun_iff_condExp_inter_preimage_eq_mul mZ mA).mp hc
    {1} _ (measurableSet_singleton _) hset
  rw [hcase, Set.inter_self] at hf
  let q : Block → I := fun b => bit ((b (head 0)).xor (b (head 1)))
  have mq : Measurable q := hfbit.comp ((measurable_of_countable
    (fun p : Bool × Bool => p.1.xor p.2)).comp
    (show Measurable (fun b : Block => (b (head 0), b (head 1))) by fun_prop))
  have hZeq : Z = q ∘ (fun ω : Samples => ω false) := by
    funext ω
    exact bit_parity (ω false (head 0)) (ω false (head 1)) (X (.inl 2) ω)
  have hZY : IndepFun Z Y law := by
    rw [indepFun_iff_map_prod_eq_prod_map_map mZ.aemeasurable my.aemeasurable, hYlaw, hZeq]
    have hcomp := Measure.map_prod_map blockLaw blockLaw mq mP
    have hpair : (fun ω => ((q ∘ fun ω : Samples => ω false) ω, Y ω)) =
        Prod.map q P ∘ (fun ω : Samples => (ω false, maskBlock (ω false) (ω true))) := by
      funext ω
      exact Prod.ext rfl (output_eq ω)
    rw [hpair, ← Measure.map_map (mq.prodMap mP) transformed.measurable, transformed.map_eq,
      ← hcomp, ← Measure.map_map mq (by fun_prop : Measurable (fun ω : Samples => ω false))]
    rw [show law.map (fun ω => ω false) = blockLaw from Measure.infinitePi_map_eval _ _]
  have hevent : MeasurableSet[MeasurableSpace.comap Z inferInstance] event :=
    ⟨{1}, measurableSet_singleton _, rfl⟩
  have hconst := condExp_indep_eq mZ.comap_le my.comap_le
    (stronglyMeasurable_const.indicator hevent : StronglyMeasurable[MeasurableSpace.comap Z inferInstance]
      (event.indicator fun _ => (1 : ℝ))) hZY
  have hhalf : law.real event = 1 / 2 := by
    have hm : law.map Z = blockLaw.map q := by
      rw [hZeq, ← Measure.map_map mq (by fun_prop)]
      rw [show law.map (fun ω => ω false) = blockLaw from Measure.infinitePi_map_eval _ _]
    have hb : blockLaw.map (fun b : Block => (b (head 0), b (head 1))) = coin.prod coin :=
      Measure.infinitePi_map_eval_prod (by decide : head 0 ≠ head 1)
    rw [measureReal_def, show law event = (law.map Z) {1} from
      (Measure.map_apply mZ (measurableSet_singleton _)).symm, hm]
    let bf : Bool × Bool → I := fun p => bit (p.1.xor p.2)
    have mb : Measurable bf := measurable_of_countable _
    change ((blockLaw.map (bf ∘ fun b => (b (head 0), b (head 1)))) {1}).toReal = _
    rw [← Measure.map_map mb (by fun_prop), hb, Measure.map_apply mb (measurableSet_singleton _)]
    have hs : bf ⁻¹' ({1} : Set I) =
        ({true} ×ˢ {false}) ∪ ({false} ×ˢ {true}) := by
      ext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> simp [bf, bit]
    rw [hs, measure_union (by simp) (by simp), Measure.prod_prod, Measure.prod_prod]
    have ht : coin {true} = unitInterval.toNNReal fair := by simp [coin]
    have hf' : coin {false} = unitInterval.toNNReal fair := by simp [coin, symm_fair]
    rw [ht, hf', ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_toReal]
    change (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (1 / 2) = 1 / 2
    norm_num
  rw [integral_indicator (mZ (measurableSet_singleton (1 : I))), setIntegral_const, smul_eq_mul, mul_one, hhalf] at hconst
  let obsSpace : MeasurableSpace Samples := MeasurableSpace.comap Y inferInstance
  have hfalse : ∀ᵐ _ : Samples ∂law, False := by
    filter_upwards [hf, hconst] with ω hω hcω
    change law[(event.indicator fun _ => (1 : ℝ)) | obsSpace] ω = _ at hcω
    change law[(event.indicator fun _ => (1 : ℝ)) | obsSpace] ω =
      law[(event.indicator fun _ => (1 : ℝ)) | obsSpace] ω * law[(event.indicator fun _ => (1 : ℝ)) | obsSpace] ω at hω
    rw [hcω] at hω
    norm_num at hω
  exact hfalse.exists.elim fun _ h => h
