import OMAStatements.S_mo_390035

open MeasureTheory Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_390035.main := by
  intro H K G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ν η _ _ _ _ i j e φ he hφ hconj
  let π := ν.prod η
  let T (h : H) (k : K) : H × K → H × K :=
    Prod.map (fun a => h * φ k a) (fun b => k * b)
  have hT (h : H) (k : K) : Measurable (T h k) :=
    ((measurable_const_mul h).comp (hφ k)).prodMap (measurable_const_mul k)
  have hw (h : H) (k : K) : (e (h, k) * ·) ∘ e = e ∘ T h k := by
    funext p
    rcases p with ⟨a, b⟩
    change e (h, k) * e (a, b) = e (h * φ k a, k * b)
    simp only [he, map_mul, mul_assoc]
    rw [← mul_assoc (j k), hconj]
    simp only [mul_assoc]
  have hmap (h : H) (k : K) : Measure.map (e (h, k) * ·) (Measure.map e π) =
      Measure.map e (Measure.map (T h k) π) := by
    rw [Measure.map_map (measurable_const_mul _) e.measurable,
      Measure.map_map e.measurable (hT h k), hw]
  constructor
  · intro hh k
    let : (Measure.map e π).IsHaarMeasure := hh
    refine ⟨hφ k, ?_⟩
    have hi := (measurePreserving_mul_left (Measure.map e π) (e (1, k))).map_eq
    rw [hmap] at hi
    have he' := e.measurableEmbedding.map_injective hi
    have hp : (Measure.map (φ k) ν).prod η = ν.prod η := by
      calc
        _ = (Measure.map (φ k) ν).prod (Measure.map (k * ·) η) :=
          congrArg _ (measurePreserving_mul_left η k).map_eq.symm
        _ = _ := (Measure.map_prod_map ν η (hφ k) (measurable_const_mul k)).trans
          (by simpa [T, π] using he')
    obtain ⟨C, hC, hN⟩ := exists_compact_mem_nhds (1 : K)
    have hpos : η C ≠ 0 := (η.measure_pos_of_mem_nhds hN).ne'
    have hfinite : η C ≠ ⊤ := hC.measure_lt_top.ne
    ext A hA
    have hx := congrArg (fun m : Measure (H × K) => m (A ×ˢ C)) hp
    rw [Measure.prod_prod, Measure.prod_prod] at hx
    exact (ENNReal.mul_left_inj hpos hfinite).mp hx
  · intro hpres
    refine { toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map π e
             toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
             map_mul_left_eq_self := ?_ }
    intro g
    obtain ⟨⟨h, k⟩, rfl⟩ := e.surjective g
    rw [hmap]
    congr 1
    exact ((measurePreserving_mul_left ν h).comp (hpres k)).prod
      (measurePreserving_mul_left η k) |>.map_eq
