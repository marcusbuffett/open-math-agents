import OMAStatements.S_mo_286234


open Function OMA.S_mo_286234

theorem OMA.solution : type_of% @OMA.S_mo_286234.main := by
  classical
  intro f n hn
  let Points := {x : ℕ+ // minimalPeriod f x = n}
  let orbit : Points → InvariantOrbits f n := fun x => ⟨periodicOrbit f x.val, ⟨x, rfl⟩⟩
  have hsurj : Surjective orbit := by
    rintro ⟨c, x, rfl⟩
    exact ⟨x, rfl⟩
  have heach (c : InvariantOrbits f n) : Nonempty ({x // orbit x = c} ≃ Fin n) := by
    obtain ⟨y, rfl⟩ := hsurj c
    have hy : y.val ∈ periodicPts f :=
      minimalPeriod_pos_iff_mem_periodicPts.mp (by simpa only [y.property] using hn)
    let a : Fin n → {x // orbit x = orbit y} := fun k =>
      ⟨⟨f^[k.val] y.val, (minimalPeriod_apply_iterate hy _).trans y.property⟩,
        Subtype.ext (periodicOrbit_apply_iterate_eq hy _)⟩
    have hb : Bijective a := by
      constructor
      · intro i j h
        apply Fin.ext
        have he := congrArg (fun x : {x // orbit x = orbit y} => x.val.val) h
        change f^[i.val] y.val = f^[j.val] y.val at he
        exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
          (by simpa only [y.property] using i.isLt)
          (by simpa only [y.property] using j.isLt)).mp he
      · rintro ⟨x, hx⟩
        have hxp : x.val ∈ periodicPts f :=
          minimalPeriod_pos_iff_mem_periodicPts.mp (by simpa only [x.property] using hn)
        have hEq : periodicOrbit f x.val = periodicOrbit f y.val := congrArg Subtype.val hx
        have hmem := self_mem_periodicOrbit hxp
        rw [hEq, mem_periodicOrbit_iff hy] at hmem
        obtain ⟨k, hk⟩ := hmem
        refine ⟨⟨k % n, Nat.mod_lt _ hn⟩, Subtype.ext (Subtype.ext ?_)⟩
        change f^[k % n] y.val = x.val
        simpa only [y.property] using (iterate_mod_minimalPeriod_eq (x := y.val) (n := k)).trans hk
    exact ⟨(Equiv.ofBijective a hb).symm⟩
  let e := Equiv.sigmaCongrRight fun c => Classical.choice (heach c)
  exact ⟨(Equiv.sigmaFiberEquiv orbit).symm.trans (e.trans (Equiv.sigmaEquivProd _ _))⟩
