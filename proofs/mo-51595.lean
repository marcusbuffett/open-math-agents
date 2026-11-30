import OMAStatements.S_mo_51595

open OMA.S_mo_51595

theorem OMA.solution : type_of% @OMA.S_mo_51595.main := by
  intro V Colors _ _ _ _ G lists k hk
  classical
  dsimp only
  let cycles := frustrated G lists
  let gain (s : Finset V) (v : V) := broken cycles (insert v s) \ broken cycles s
  have hselect (s : Finset V) : ∃ v : V, ∀ w : V, (gain s w).card ≤ (gain s v).card := by
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image (Finset.univ : Finset V)
      (fun w => (gain s w).card) Finset.univ_nonempty
    exact ⟨v, fun w => hv w (Finset.mem_univ w)⟩
  choose pick hpick using hselect
  let chosen : ℕ → Finset V := Nat.rec ∅ (fun _ s => insert (pick s) s)
  have hcard (t : ℕ) : (chosen t).card ≤ t := by
    induction t with
    | zero => simp [chosen]
    | succ t ht =>
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ht)
  have hgain (s : Finset V) (v : V) :
      (gain s v).card + (broken cycles s).card = (broken cycles (insert v s)).card := by
    apply Finset.card_sdiff_add_card_eq_card
    intro c hc
    obtain ⟨hc, a, ha, hav⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hc, a, Finset.mem_insert_of_mem ha, hav⟩
  refine ⟨chosen, rfl, hcard k, ?_, ?_⟩
  · intro t
    refine ⟨pick (chosen t), rfl, fun w => ?_⟩
    change (broken cycles (insert w (chosen t))).card ≤
      (broken cycles (insert (pick (chosen t)) (chosen t))).card
    rw [← hgain, ← hgain]
    exact Nat.add_le_add_right (hpick _ _) _
  · intro other ho
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    let q : ℝ := 1 - 1 / k
    have hq : 0 ≤ q := by
      apply sub_nonneg.mpr
      exact (div_le_iff₀ hk').mpr (by rw [one_mul]; exact_mod_cast (Nat.succ_le_of_lt hk))
    let opt : ℝ := (broken cycles other).card
    let value (s : Finset V) : ℝ := (broken cycles s).card
    have hcovered (s : Finset V) :
        opt - value s ≤ (k : ℝ) * ((gain s (pick s)).card : ℝ) := by
      have hsub : broken cycles other \ broken cycles s ⊆ other.biUnion (gain s) := by
        intro c hc
        obtain ⟨hco, hcs⟩ := Finset.mem_sdiff.mp hc
        obtain ⟨hcc, v, hv, hvc⟩ := Finset.mem_filter.mp hco
        apply Finset.mem_biUnion.mpr
        refine ⟨v, hv, Finset.mem_sdiff.mpr ⟨?_, hcs⟩⟩
        exact Finset.mem_filter.mpr ⟨hcc, v, Finset.mem_insert_self _ _, hvc⟩
      have hdiff : (broken cycles other \ broken cycles s).card ≤
          k * (gain s (pick s)).card := by
        calc
          _ ≤ (other.biUnion (gain s)).card := Finset.card_le_card hsub
          _ ≤ ∑ v ∈ other, (gain s v).card := Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ other, (gain s (pick s)).card :=
            Finset.sum_le_sum fun v _ => hpick s v
          _ ≤ _ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact Nat.mul_le_mul_right _ ho
      have hadd := Finset.card_le_card_sdiff_add_card
        (s := broken cycles other) (t := broken cycles s)
      have ht : (broken cycles other).card ≤ k * (gain s (pick s)).card + (broken cycles s).card :=
        hadd.trans (Nat.add_le_add_right hdiff _)
      exact sub_le_iff_le_add.mpr (by dsimp [opt, value]; exact_mod_cast ht)
    have hstep (t : ℕ) : opt - value (chosen (t + 1)) ≤ q * (opt - value (chosen t)) := by
      let s := chosen t
      let extra : ℝ := (gain s (pick s)).card
      have he : extra + value s = value (chosen (t + 1)) := by
        change extra + value s = (broken cycles (insert (pick s) s)).card
        dsimp [extra, value]
        exact_mod_cast hgain s (pick s)
      have hδ : (opt - value s) / k ≤ extra := (div_le_iff₀ hk').mpr (by
        rw [mul_comm]
        exact hcovered s)
      calc
        _ = opt - value s - extra := by rw [← he]; ring
        _ ≤ opt - value s - (opt - value s) / k := sub_le_sub_left hδ _
        _ = _ := by dsimp [q, s]; ring
    have hind (t : ℕ) : opt - value (chosen t) ≤ q ^ t * opt := by
      induction t with
      | zero => simp [chosen, value, broken]
      | succ t ht =>
        calc
          _ ≤ q * (opt - value (chosen t)) := hstep t
          _ ≤ q * (q ^ t * opt) := mul_le_mul_of_nonneg_left ht hq
          _ = _ := by rw [pow_succ']; ring
    have h := hind k
    change (1 - q ^ k) * opt ≤ value (chosen k)
    linarith
