import OMAStatements.S_mo_499150

open OMA.S_mo_499150

theorem OMA.solution : type_of% @OMA.S_mo_499150.main := by
  constructor
  · intro P _ _ _ _
    let : DecidablePred (orderedTable (P := P)) := fun m => by unfold orderedTable; infer_instance
    let : DecidablePred (hasIdentity (P := P)) := fun m => by unfold hasIdentity; infer_instance
    refine ⟨Finset.univ.filter orderedTable,
      (Finset.univ.filter orderedTable).filter hasIdentity, ?_, ?_⟩
    · intro m
      simp
    · intro m
      simp
  · intro P _ m
    constructor
    · rintro ⟨⟨assoc, inv, comm⟩, order⟩
      have idem (a : P) : m a a = a := by
        obtain ⟨b, hab, _⟩ := inv a
        let e := m a b
        have hea : m e a = a := hab
        have he : m e e = e := by
          change m (m a b) (m a b) = m a b
          rw [← assoc, hab]
        rcases le_total a e with hae | hea'
        · obtain ⟨f, hf, hfe⟩ := (order a e).mpr hae
          calc
            m a a = m (m f e) (m f e) := by rw [hfe]
            _ = m (m (m f e) f) e := (assoc (m f e) f e).symm
            _ = m (m f (m e f)) e := congrArg (fun x => m x e) (assoc f e f)
            _ = m (m f (m f e)) e := by rw [comm e f he hf]
            _ = m (m (m f f) e) e := congrArg (fun x => m x e) (assoc f f e).symm
            _ = m f e := by rw [hf, assoc, he]
            _ = a := hfe
        · obtain ⟨f, hf, hfa⟩ := (order e a).mpr hea'
          have hfe : m f e = e := by
            rw [← hfa, ← assoc, hf]
          have hae : a = e := calc
            a = m e a := hea.symm
            _ = m (m f e) a := by rw [hfe]
            _ = m f (m e a) := assoc f e a
            _ = e := by rw [hea, hfa]
          rw [hae]
          exact he
      have hcomm (a b : P) := comm a b (idem a) (idem b)
      have hmin (a b : P) (h : a ≤ b) : m a b = a := by
        obtain ⟨e, _, he⟩ := (order a b).mpr h
        rw [← he, assoc, idem b]
      intro a b
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, hmin a b hab]
      · rw [min_eq_right hba, hcomm a b, hmin b a hba]
    · intro h
      have hm : m = min := funext fun a => funext fun b => h a b
      subst m
      refine ⟨⟨min_assoc, fun a => ⟨a, by simp⟩, fun a b _ _ => min_comm a b⟩, ?_⟩
      intro a b
      constructor
      · rintro ⟨e, _, rfl⟩
        exact min_le_right _ _
      · intro hab
        exact ⟨a, min_self a, min_eq_left hab⟩
