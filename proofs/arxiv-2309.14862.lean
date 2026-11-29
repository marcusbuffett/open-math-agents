import OMAStatements.S_arxiv_2309_14862

open OMA.S_arxiv_2309_14862

private def pattern (a b : Bool) (i : Bool) : Bool := if i then b else a

private theorem two_intervals (P : (Bool → Bool) → Prop) (hempty : P (pattern false false)) :
    ∃ lo hi : Bool → ℝ, (∀ b, 0 ≤ lo b ∧ hi b ≤ 3) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 3,
        ∃ s, P s ∧ ∀ b, t ∈ Set.Icc (lo b) (hi b) ↔ s b = true) ∧
      ∀ s, P s → ∃ t ∈ Set.Icc (0 : ℝ) 3,
        ∀ b, t ∈ Set.Icc (lo b) (hi b) ↔ s b = true := by
  classical
  let A := P (pattern true false)
  let B := P (pattern false true)
  let C := P (pattern true true)
  let lo (b : Bool) : ℝ :=
    if b then (if C then 2 else 3) else (if A ∨ ¬ C then 1 else 2)
  let hi (b : Bool) : ℝ :=
    if b then (if B then 3 else if C then 2 else 1) else
      (if C then 2 else if A then 1 else 0)
  let Hit (t : ℝ) (b : Bool) := t ∈ Set.Icc (lo b) (hi b)
  have brange (b : Bool) : 0 ≤ lo b ∧ hi b ≤ 3 := by
    cases b <;> simp only [lo, hi, Bool.false_eq_true, if_false, if_true] <;>
      split_ifs <;> norm_num
  have at0 : ∀ b, ¬ Hit 0 b := by
    intro b
    cases b <;> simp only [Hit, lo, hi, Set.mem_Icc, Bool.false_eq_true, if_false, if_true] <;>
      split_ifs <;> norm_num
  have at1 (ha : A) : Hit 1 false ∧ ¬ Hit 1 true := by
    by_cases hc : C <;> by_cases hb : B <;> norm_num [Hit, lo, hi, ha, hb, hc]
  have at2 (hc : C) : Hit 2 false ∧ Hit 2 true := by
    by_cases ha : A <;> by_cases hb : B <;> norm_num [Hit, lo, hi, ha, hb, hc]
  have at3 (hb : B) : ¬ Hit 3 false ∧ Hit 3 true := by
    by_cases ha : A <;> by_cases hc : C <;> norm_num [Hit, lo, hi, ha, hb, hc]
  refine ⟨lo, hi, brange, ?_, ?_⟩
  · intro t _
    change ∃ s, P s ∧ ∀ b, Hit t b ↔ s b = true
    by_cases hf : Hit t false <;> by_cases ht : Hit t true
    · have hc : C := by
        by_contra hn
        by_cases ha : A <;> by_cases hb : B <;> simp [Hit, lo, hi, ha, hb, hn] at hf ht <;>
          first | linarith [hf.2, ht.1] | linarith [hf, ht.1] | linarith [hf.2, ht] | linarith [hf, ht]
      exact ⟨pattern true true, hc, by intro b; cases b <;> simp [pattern, hf, ht]⟩
    · have ha : A := by
        by_contra hn
        by_cases hc : C
        · have hx : t = 2 := by
            have h := hf
            simp [Hit, lo, hi, hc, hn] at h
            linarith [h.1, h.2]
          exact ht (hx ▸ (at2 hc).2)
        · have h := hf
          simp [Hit, lo, hi, hc, hn] at h
          linarith [h.1, h.2]
      exact ⟨pattern true false, ha, by intro b; cases b <;> simp [pattern, hf, ht]⟩
    · have hb : B := by
        by_contra hn
        by_cases hc : C
        · have hx : t = 2 := by
            have h := ht
            simp [Hit, lo, hi, hc, hn] at h
            linarith [h.1, h.2]
          exact hf (hx ▸ (at2 hc).1)
        · have h := ht
          simp [Hit, lo, hi, hc, hn] at h
          linarith [h.1, h.2]
      exact ⟨pattern false true, hb, by intro b; cases b <;> simp [pattern, hf, ht]⟩
    · exact ⟨pattern false false, hempty, by intro b; cases b <;> simp [pattern, hf, ht]⟩
  · intro s hs
    have he : s = pattern (s false) (s true) := by
      funext b
      cases b <;> rfl
    rw [he] at hs ⊢
    cases hf : s false <;> cases ht : s true
    · refine ⟨0, by norm_num, fun b => ?_⟩
      change Hit 0 b ↔ pattern false false b = true
      cases b <;> simp [pattern, at0]
    · refine ⟨3, by norm_num, fun b => ?_⟩
      change Hit 3 b ↔ pattern false true b = true
      obtain ⟨ha, hb⟩ := at3 (by simpa only [hf, ht] using hs)
      cases b <;> simp [pattern, ha, hb]
    · refine ⟨1, by norm_num, fun b => ?_⟩
      change Hit 1 b ↔ pattern true false b = true
      obtain ⟨ha, hb⟩ := at1 (by simpa only [hf, ht] using hs)
      cases b <;> simp [pattern, ha, hb]
    · refine ⟨2, by norm_num, fun b => ?_⟩
      change Hit 2 b ↔ pattern true true b = true
      obtain ⟨ha, hb⟩ := at2 (by simpa only [hf, ht] using hs)
      cases b <;> simp [pattern, ha, hb]

private theorem ordered_boxes : ∀ n : ℕ, let I := Bool ⊕ Fin n
    ∀ requires forbids : I → I → Prop,
      (∀ i, requires i i) →
      (∀ ⦃i j k⦄, requires i j → requires j k → requires i k) →
      (∀ ⦃i j⦄, forbids i j → forbids j i) →
      (∀ i j k, requires i j → forbids j k → forbids i k) →
      (∀ (j : Fin n) (b : Bool), ¬ requires (.inr j) (.inl b)) →
      ∃ lo hi : I → Option (Fin n) → ℝ,
        ∀ S : I → Bool, Satisfies requires forbids S ↔
          ∃ x : Option (Fin n) → ℝ, ∀ i,
            S i = true ↔ ∀ k, x k ∈ Set.Icc (lo i k) (hi i k) := by
  intro n
  dsimp
  intro req no refl trans symm inherit first
  classical
  let I := Bool ⊕ Fin n
  let P (a : Bool → Bool) : Prop :=
    ∃ S : I → Bool, Satisfies req no S ∧ ∀ b, a b = S (.inl b)
  have empty : P (pattern false false) := by
    refine ⟨fun _ => false, ⟨?_, ?_⟩, fun b => ?_⟩
    · simp
    · simp
    · cases b <;> rfl
  obtain ⟨left, right, hrange, hsound, hcomplete⟩ := two_intervals P empty
  let lo (i : I) (j : Option (Fin n)) : ℝ := match j with
    | none => i.elim left (fun _ => 0)
    | some k => if req i (.inr k) then 2 else 0
  let hi (i : I) (j : Option (Fin n)) : ℝ := match j with
    | none => i.elim right (fun _ => 3)
    | some k => if no i (.inr k) then 1 else 3
  refine ⟨lo, hi, fun S => ?_⟩
  constructor
  · intro h
    obtain ⟨t, ht, htest⟩ := hcomplete (fun b => S (.inl b)) ⟨S, h, fun _ => rfl⟩
    let x (j : Option (Fin n)) : ℝ := match j with
      | none => t
      | some k => if S (.inr k) = true then 2 else 0
    refine ⟨x, fun i => ⟨?_, ?_⟩⟩
    · intro hsi j
      cases j with
      | none =>
        cases i with
        | inl b => exact (htest b).mpr hsi
        | inr k => exact ht
      | some k =>
        change (if req i (.inr k) then (2 : ℝ) else 0) ≤ x (some k) ∧
          x (some k) ≤ (if no i (.inr k) then (1 : ℝ) else 3)
        constructor
        · by_cases hd : req i (.inr k)
          · norm_num [x, hd, h.1 i (.inr k) hd hsi]
          · by_cases hk : S (.inr k) = true <;> norm_num [x, hd, hk]
        · by_cases hd : no i (.inr k)
          · have hk : S (.inr k) ≠ true := fun hh => h.2 i (.inr k) hd hsi hh
            norm_num [x, hd, hk]
          · by_cases hk : S (.inr k) = true <;> norm_num [x, hd, hk]
    · intro hm
      cases i with
      | inl b => exact (htest b).mp (hm none)
      | inr k =>
        have hh := (hm (some k)).1
        change (if req (.inr k) (.inr k) then (2 : ℝ) else 0) ≤
          (if S (.inr k) = true then (2 : ℝ) else 0) at hh
        by_contra hn
        norm_num [refl (.inr k), hn] at hh
  · rintro ⟨x, hx⟩
    have headOfActive (i : I) (h : S i = true) : x none ∈ Set.Icc (0 : ℝ) 3 := by
      have hh := (hx i).mp h none
      cases i with
      | inl b => exact ⟨(hrange b).1.trans hh.1, hh.2.trans (hrange b).2⟩
      | inr k => exact hh
    have shadow (i : I) (h : S i = true) :
        ∃ s : I → Bool, Satisfies req no s ∧
          ∀ b, x none ∈ Set.Icc (left b) (right b) ↔ s (.inl b) = true := by
      obtain ⟨p, ⟨s, hs, he⟩, hp⟩ := hsound (x none) (headOfActive i h)
      exact ⟨s, hs, fun b => (hp b).trans (by rw [he b])⟩
    refine ⟨?_, ?_⟩
    · intro i j hij hsi
      apply (hx j).mpr
      intro k
      cases k with
      | none =>
        cases j with
        | inr j => exact headOfActive i hsi
        | inl b =>
          cases i with
          | inr i => exact (first i b hij).elim
          | inl a =>
            obtain ⟨s, hs, hp⟩ := shadow (.inl a) hsi
            exact (hp b).mpr (hs.1 _ _ hij ((hp a).mp ((hx (.inl a)).mp hsi none)))
      | some k =>
        have hm := (hx i).mp hsi (some k)
        change (if req j (.inr k) then (2 : ℝ) else 0) ≤ x (some k) ∧
          x (some k) ≤ (if no j (.inr k) then (1 : ℝ) else 3)
        change (if req i (.inr k) then (2 : ℝ) else 0) ≤ x (some k) ∧
          x (some k) ≤ (if no i (.inr k) then (1 : ℝ) else 3) at hm
        constructor
        · by_cases hh : req j (.inr k)
          · simpa [hh, trans hij hh] using hm.1
          · rw [if_neg hh]
            exact le_trans (by split_ifs <;> norm_num) hm.1
        · by_cases hh : no j (.inr k)
          · simpa [hh, inherit i j (.inr k) hij hh] using hm.2
          · rw [if_neg hh]
            exact hm.2.trans (by split_ifs <;> norm_num)
    · have tailConflict (i : I) (k : Fin n) (hn : no i (.inr k))
          (hai : S i = true) (hak : S (.inr k) = true) : False := by
        have hu := ((hx i).mp hai (some k)).2
        have hl := ((hx (.inr k)).mp hak (some k)).1
        change x (some k) ≤ (if no i (.inr k) then (1 : ℝ) else 3) at hu
        change (if req (.inr k) (.inr k) then (2 : ℝ) else 0) ≤ x (some k) at hl
        rw [if_pos hn] at hu
        rw [if_pos (refl _)] at hl
        linarith
      intro i j hn hai haj
      cases j with
      | inr k => exact tailConflict i k hn hai haj
      | inl b =>
        cases i with
        | inr k => exact tailConflict (.inl b) k (symm hn) haj hai
        | inl a =>
          obtain ⟨s, hs, hp⟩ := shadow (.inl a) hai
          exact hs.2 _ _ hn ((hp a).mp ((hx (.inl a)).mp hai none))
            ((hp b).mp ((hx (.inl b)).mp haj none))

private theorem all_boxes (m : ℕ) (req no : Fin m → Fin m → Prop)
    (rr : ∀ i, req i i)
    (rt : ∀ ⦃i j k⦄, req i j → req j k → req i k)
    (ns : ∀ ⦃i j⦄, no i j → no j i)
    (down : ∀ i j k, req i j → no j k → no i k) :
    ∃ lo hi : Fin m → Fin (max 1 (m-1)) → ℝ,
      ∀ S : Fin m → Bool, Satisfies req no S ↔
        ∃ x : Fin (max 1 (m-1)) → ℝ, ∀ i,
          S i = true ↔ ∀ k, x k ∈ Set.Icc (lo i k) (hi i k) := by
  classical
  let s : Setoid (Fin m) :=
    ⟨fun a b => req a b ∧ req b a,
      ⟨fun a => ⟨rr a, rr a⟩, fun h => ⟨h.2, h.1⟩,
        fun h h' => ⟨rt h.1 h'.1, rt h'.2 h.2⟩⟩⟩
  let Q := Quotient s
  let q : Fin m → Q := Quotient.mk s
  let : Fintype Q := Quotient.fintype s
  have rep (i : Fin m) : req (q i).out i ∧ req i (q i).out :=
    Quotient.exact (Quotient.out_eq (q i))
  let rq (a b : Q) := req a.out b.out
  let nq (a b : Q) := no a.out b.out
  have hreq (i j : Fin m) : rq (q i) (q j) ↔ req i j :=
    ⟨fun h => rt (rep i).2 (rt h (rep j).1), fun h => rt (rep i).1 (rt h (rep j).2)⟩
  have hno (i j : Fin m) : nq (q i) (q j) ↔ no i j := by
    constructor
    · intro h
      exact ns (down j (q j).out i (rep j).2 (ns (down i (q i).out _ (rep i).2 h)))
    · intro h
      exact ns (down (q j).out j (q i).out (rep j).1
        (ns (down (q i).out i j (rep i).1 h)))
  let J := Q ⊕ Fin (2 - Fintype.card Q)
  let rj : J → J → Prop
    | .inl a, .inl b => rq a b
    | .inr a, .inr b => a = b
    | _, _ => False
  let nj : J → J → Prop
    | .inl a, .inl b => nq a b
    | _, _ => False
  let orderJ : IsPartialOrder J rj :=
    { refl := fun a => by cases a <;> first | exact rr _ | rfl
      trans := fun a b c hab hbc => by
        cases a <;> cases b <;> cases c <;> simp only [rj] at *
        · exact rt hab hbc
        · exact hab.trans hbc
      antisymm := fun a b hab hba => by
        cases a <;> cases b <;> simp only [rj] at *
        · rename_i a b
          have h : s.r a.out b.out := ⟨hab, hba⟩
          have he : Quotient.mk s a.out = Quotient.mk s b.out := Quotient.sound h
          simpa only [Quotient.out_eq] using congrArg (Sum.inl : Q → J) he
        · exact congrArg (Sum.inr : Fin (2 - Fintype.card Q) → J) hab }
  obtain ⟨rel, relOrder, hExt⟩ := @extend_partialOrder J rj orderJ
  let sorted : LinearOrder J :=
    { le := rel
      lt := fun a b => rel a b ∧ ¬ rel b a
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := relOrder.refl
      le_trans := relOrder.trans
      le_antisymm := relOrder.antisymm
      le_total := relOrder.total
      toDecidableLE := Classical.decRel _ }
  let k := Fintype.card J - 2
  have cardJ : Fintype.card J = 2 + k := by
    dsimp [k, J]
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  let increasing : @OrderIso (Fin (2+k)) J inferInstance sorted.toLE :=
    @Fintype.orderIsoFinOfCardEq J sorted inferInstance (2+k) cardJ
  let labels : Bool ⊕ Fin k ≃ J :=
    ((Equiv.sumCongr finTwoEquiv.symm (Equiv.refl _)).trans finSumFinEquiv).trans
      increasing.toEquiv
  have no_from_tail (j : Fin k) (b : Bool) :
      ¬ rj (labels (.inr j)) (labels (.inl b)) := by
    intro hr
    have hl : @LE.le J sorted.toLE (increasing (Fin.natAdd 2 j))
        (increasing (Fin.castAdd k (finTwoEquiv.symm b))) :=
      hExt _ _ hr
    have hh := (@OrderIso.le_iff_le (Fin (2+k)) J inferInstance sorted.toLE increasing _ _).mp hl
    change 2 + j.val ≤ (finTwoEquiv.symm b).val at hh
    have ht := (finTwoEquiv.symm b).isLt
    omega
  have sym_j ⦃a b : J⦄ (h : nj a b) : nj b a := by
    cases a <;> cases b <;> simp only [nj] at *
    exact ns h
  have down_j (a b c : J) (h : rj a b) (hn : nj b c) : nj a c := by
    cases a <;> cases b <;> cases c <;> simp only [rj, nj] at *
    exact down _ _ _ h hn
  obtain ⟨lo, hi, hbox⟩ := ordered_boxes k
    (fun a b => rj (labels a) (labels b)) (fun a b => nj (labels a) (labels b))
    (fun a => orderJ.refl (labels a))
    (by intro a b c h h'; exact orderJ.trans (labels a) (labels b) (labels c) h h')
    (by intro a b h; exact sym_j h)
    (fun _ _ _ h h' => down_j _ _ _ h h') no_from_tail
  let vertex (i : Fin m) := labels.symm (.inl (q i))
  have vr (i j : Fin m) : rj (labels (vertex i)) (labels (vertex j)) ↔ req i j := by
    simpa only [vertex, Equiv.apply_symm_apply] using hreq i j
  have vn (i j : Fin m) : nj (labels (vertex i)) (labels (vertex j)) ↔ no i j := by
    simpa only [vertex, Equiv.apply_symm_apply] using hno i j
  have dim : Fintype.card (Option (Fin k)) ≤ max 1 (m-1) := by
    rw [Fintype.card_option, Fintype.card_fin]
    have hQ : Fintype.card Q ≤ m := by simpa using Fintype.card_quotient_le s
    dsimp [k, J]
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  let coord : Option (Fin k) ↪ Fin (max 1 (m-1)) :=
    (Fintype.equivFin (Option (Fin k))).toEmbedding.trans (Fin.castLEEmb dim)
  let inverse := Function.invFun coord
  have inv (k : Option (Fin k)) : inverse (coord k) = k :=
    Function.leftInverse_invFun coord.injective k
  let lower (i : Fin m) (j : Fin (max 1 (m-1))) :=
    if j ∈ Set.range coord then lo (vertex i) (inverse j) else 0
  let upper (i : Fin m) (j : Fin (max 1 (m-1))) :=
    if j ∈ Set.range coord then hi (vertex i) (inverse j) else 1
  have lower_in (i : Fin m) (j : Option (Fin k)) : lower i (coord j) = lo (vertex i) j := by
    simp [lower, inv]
  have upper_in (i : Fin m) (j : Option (Fin k)) : upper i (coord j) = hi (vertex i) j := by
    simp [upper, inv]
  refine ⟨lower, upper, fun S => ?_⟩
  constructor
  · intro hs
    let S' : J → Bool := Sum.elim (fun a : Q => S a.out) (fun _ => false)
    have match_at (i : Fin m) : S' (labels (vertex i)) = S i := by
      unfold vertex
      rw [Equiv.apply_symm_apply]
      apply Bool.eq_iff_iff.mpr
      exact ⟨hs.1 _ _ (rep i).1, hs.1 _ _ (rep i).2⟩
    have validJ : Satisfies rj nj S' := by
      constructor
      · intro a b h hs'
        cases a <;> cases b <;> simp only [rj, S', Sum.elim_inl, Sum.elim_inr] at *
        · exact hs.1 _ _ h hs'
        · exact hs'
      · intro a b h ha hb
        cases a <;> cases b <;> simp only [nj, S', Sum.elim_inl, Sum.elim_inr] at *
        exact hs.2 _ _ h ha hb
    obtain ⟨x, hx⟩ := (hbox (fun a => S' (labels a))).mp
      ⟨fun _ _ h => validJ.1 _ _ h, fun _ _ h => validJ.2 _ _ h⟩
    let y (j : Fin (max 1 (m-1))) := if j ∈ Set.range coord then x (inverse j) else 0
    have ye (j : Option (Fin k)) : y (coord j) = x j := by simp [y, inv]
    refine ⟨y, fun i => ?_⟩
    rw [← match_at i, hx (vertex i)]
    constructor
    · intro h j
      by_cases hj : j ∈ Set.range coord
      · obtain ⟨j', rfl⟩ := hj
        simpa only [ye, lower_in, upper_in] using h j'
      · simp only [y, lower, upper, if_neg hj, Set.mem_Icc, le_refl, zero_le_one, and_self]
    · intro h j
      simpa only [ye, lower_in, upper_in] using h (coord j)
  · rintro ⟨x, hx⟩
    by_cases hExtra : ∀ j ∉ Set.range coord, x j ∈ Set.Icc (0 : ℝ) 1
    · let S' (i : Bool ⊕ Fin k) : Bool :=
        decide (∀ j, x (coord j) ∈ Set.Icc (lo i j) (hi i j))
      have valid := (hbox S').mpr ⟨fun j => x (coord j), fun i => by
        simp only [S', decide_eq_true_eq]⟩
      have match_at (i : Fin m) : S' (vertex i) = true ↔ S i = true := by
        rw [hx i]
        change decide (∀ j, x (coord j) ∈ Set.Icc (lo (vertex i) j) (hi (vertex i) j)) = true ↔ _
        rw [decide_eq_true_eq]
        constructor
        · intro h j
          by_cases hj : j ∈ Set.range coord
          · obtain ⟨j', rfl⟩ := hj
            simpa only [lower_in, upper_in] using h j'
          · simpa only [lower, upper, if_neg hj] using hExtra j hj
        · intro h j
          simpa only [lower_in, upper_in] using h (coord j)
      exact ⟨fun i j h h' => (match_at j).mp
          (valid.1 _ _ ((vr i j).mpr h) ((match_at i).mpr h')),
        fun i j h ha hb => valid.2 _ _ ((vn i j).mpr h) ((match_at i).mpr ha) ((match_at j).mpr hb)⟩
    · push Not at hExtra
      obtain ⟨j, hj, hj'⟩ := hExtra
      have denied (i : Fin m) (h : S i = true) : False := by
        apply hj'
        simpa only [lower, upper, if_neg hj] using (hx i).mp h j
      exact ⟨fun i _ _ h => (denied i h).elim, fun i _ _ h _ => denied i h⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_14862.main := by
  intro m C hC
  let req (i j : Fin m) := ∀ T, C T → T i = true → T j = true
  let no (i j : Fin m) := ∀ T, C T → T i = true → T j = true → False
  obtain ⟨lo, hi, h⟩ := all_boxes m req no
    (fun _ _ _ hm => hm)
    (by intro a b c hab hbc T ht ha; exact hbc T ht (hab T ht ha))
    (by intro a b hn T ht hb ha; exact hn T ht ha hb)
    (fun _ _ _ hr hn T ht ha hb => hn T ht (hr T ht ha) hb)
  refine ⟨lo, hi, fun S => ?_⟩
  rw [← h S]
  constructor
  · intro hs
    exact ⟨fun _ _ hr => hr S hs, fun _ _ hn => hn S hs⟩
  · intro hs
    by_contra hn
    rcases hC.2 S hn with ⟨i, j, hi, hj, hr⟩ | ⟨i, j, hi, hj, hr⟩
    · have := hs.1 i j hr hi
      simp_all
    · exact hs.2 i j hr hi hj
