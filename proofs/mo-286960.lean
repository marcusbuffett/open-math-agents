import OMAStatements.S_mo_286960
import Mathlib

open Matrix OMA.S_mo_286960

private theorem generates {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : M.det ≠ 0) :
    ∃ l : List (Gate n), (l.map gateMatrix).prod = M := by
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD
    have hd i : D i = 1 := by
      have hne : D i ≠ 0 := by
        intro hi
        apply hD
        rw [Matrix.det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 from by decide) _ hne
    have h : D = 1 := funext hd
    exact ⟨[], by simp [h]⟩
  · intro t
    rcases t with ⟨i, j, hij, c⟩
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 from by decide) c with rfl | rfl
    · exact ⟨[], by simp [Matrix.TransvectionStruct.toMatrix]⟩
    · exact ⟨[⟨(i, j), hij⟩], by simp [gateMatrix]⟩
  · rintro A B _ _ ⟨l, hl⟩ ⟨m, hm⟩
    exact ⟨l ++ m, by simp [hl, hm]⟩

private theorem shortest_bound {n : ℕ} (l : List (Gate n))
    (hmin : ∀ m : List (Gate n),
      (m.map gateMatrix).prod = (l.map gateMatrix).prod → l.length ≤ m.length) :
    l.length < 2 ^ (n * n) := by
  let partialProd : Fin (l.length + 1) → Matrix (Fin n) (Fin n) (ZMod 2) :=
    fun i => ((l.take i).map gateMatrix).prod
  have hinj : Function.Injective partialProd := by
    have noRepeat (i j : Fin (l.length + 1)) (hij : i < j) : partialProd i ≠ partialProd j := by
      intro he
      let m := l.take i ++ l.drop j
      have hm : (m.map gateMatrix).prod = (l.map gateMatrix).prod := by
        simp only [m, List.map_append, List.prod_append]
        simp only [partialProd] at he
        change ((l.take i).map gateMatrix).prod * ((l.drop j).map gateMatrix).prod = _
        rw [he, ← List.prod_append, ← List.map_append, List.take_append_drop]
      have h := hmin m hm
      have hi : (i : ℕ) ≤ l.length := by omega
      have hj : (j : ℕ) ≤ l.length := by omega
      simp [m, min_eq_left hi] at h
      omega
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (noRepeat i j hij h).elim
    · exact hij
    · exact (noRepeat j i hij h.symm).elim
  have h := Fintype.card_le_of_injective partialProd hinj
  change Fintype.card (Fin (l.length + 1)) ≤ Fintype.card (Fin n → Fin n → ZMod 2) at h
  simpa [Fintype.card_fun, ← pow_mul] using h

private theorem fixes_omitted {n : ℕ} (l : List (Gate n)) (j : Fin n)
    (h : ∀ g ∈ l, g.val.2 ≠ j) :
    (l.map gateMatrix).prod *ᵥ Pi.single j (1 : ZMod 2) = Pi.single j 1 := by
  induction l with
  | nil => exact Matrix.one_mulVec _
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih (fun a ha => h a (by simp [ha]))]
    have hg := h g (by simp)
    rw [gateMatrix, transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq]
    simp [Pi.single_eq_of_ne hg]

theorem OMA.solution : type_of% @OMA.S_mo_286960.main := by
  intro n F _ _ b r hr
  let M := scalarMatrix b r
  have hmul : scalarMatrix b (r⁻¹ * r) = scalarMatrix b r⁻¹ * scalarMatrix b r := by
    exact map_mul (Algebra.leftMulMatrix b) _ _
  have hdet : M.det ≠ 0 := by
    have hh : scalarMatrix b r⁻¹ * M = 1 := by
      rw [← hmul, inv_mul_cancel₀ hr]
      exact map_one (Algebra.leftMulMatrix b)
    intro h
    have he := congrArg Matrix.det hh
    simp [h] at he
  obtain ⟨l₀, hl₀⟩ := generates M hdet
  have hex : ∃ k : ℕ, ∃ l : List (Gate n), l.length = k ∧ (l.map gateMatrix).prod = M :=
    ⟨l₀.length, l₀, rfl, hl₀⟩
  classical
  obtain ⟨l, hlen, hprod⟩ := Nat.find_spec hex
  have hmin (m : List (Gate n)) (hm : (m.map gateMatrix).prod = M) : l.length ≤ m.length :=
    hlen ▸ Nat.find_min' hex ⟨m, rfl, hm⟩
  refine ⟨l, hprod, shortest_bound l (fun m hm => hmin m (hm.trans hprod)), hmin, ?_⟩
  intro hr1
  have hsurj : ∀ j : Fin n, j ∈ (l.map fun g => g.val.2).toFinset := by
    intro j
    by_contra hmiss
    have hfix := fixes_omitted l j (fun g hg hj =>
      hmiss (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, hj⟩)))
    rw [hprod] at hfix
    have he : (fun i => b.repr (b j) i) = Pi.single j 1 := by
      ext i
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    change (Algebra.leftMulMatrix b r) *ᵥ Pi.single j 1 = Pi.single j 1 at hfix
    have he' : (fun i => b.repr (r * b j) i) = fun i => b.repr (b j) i := by
      simpa only [he] using ((Algebra.leftMulMatrix_mulVec_repr b r (b j)).symm.trans
        (by simpa only [he] using hfix))
    have h := b.repr.injective (Finsupp.ext (congrFun he'))
    exact hr1 (mul_right_cancel₀ (b.ne_zero j) (h.trans (one_mul _).symm))
  have hc : (Finset.univ : Finset (Fin n)) ⊆ (l.map fun g => g.val.2).toFinset :=
    fun j _ => hsurj j
  exact (by simpa using Finset.card_le_card hc : n ≤ _).trans (by simpa using List.toFinset_card_le (l.map fun g => g.val.2))
