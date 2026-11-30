import OMAStatements.S_mo_286014

open OMA.S_mo_286014

private theorem eval_substitute {ι κ L : Type} [Lattice L] (w : Word ι)
    (f : ι → Word κ) (v : κ → L) :
    (w.substitute f).eval v = w.eval (fun i => (f i).eval v) := by
  induction w <;> simp_all [Word.substitute, Word.eval]

private theorem eval_map {ι L M : Type} [Lattice L] [Lattice M] (w : Word ι)
    (f : L → M) (v : ι → L)
    (hm : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hj : ∀ x y, f (x ⊔ y) = f x ⊔ f y) :
    f (w.eval v) = w.eval (fun i => f (v i)) := by
  induction w <;> simp_all [Word.eval]

theorem OMA.solution : type_of% @OMA.S_mo_286014.main := by
  intro n rels s t
  constructor
  · intro h L inst v hrels
    let lo := v none ⊓ v (some none)
    let hi := v none ⊔ v (some none)
    have hlohi : lo ≤ hi := inf_le_left.trans le_sup_left
    let _ : Fact (lo ≤ hi) := ⟨hlohi⟩
    let u (i : Fin n) : Set.Icc lo hi :=
      ⟨lo ⊔ (v (some (some i)) ⊓ hi), le_sup_left, sup_le hlohi inf_le_right⟩
    have heval (w : Word (BoundedVar n)) :
        ((w.eval (boundedVal u) : Set.Icc lo hi) : L) = (w.substitute clamp).eval v := by
      rw [eval_substitute, eval_map w Subtype.val (boundedVal u) (fun _ _ => rfl) (fun _ _ => rfl)]
      congr 1
      funext i
      rcases i with _ | (_ | i) <;> rfl
    have hi' : s.eval (boundedVal u) = t.eval (boundedVal u) := by
      apply h (Set.Icc lo hi) u
      intro p hp
      apply Subtype.ext
      rw [heval, heval]
      apply hrels (p.1.substitute clamp, p.2.substitute clamp)
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [← heval, ← heval, hi']
  · intro h L inst bound v hrels
    have hval : (fun i => (clamp i).eval (boundedVal v)) = boundedVal v := by
      funext i
      rcases i with _ | (_ | i) <;> simp [clamp, Word.eval, boundedVal]
    have heval (w : Word (BoundedVar n)) :
        (w.substitute clamp).eval (boundedVal v) = w.eval (boundedVal v) := by
      rw [eval_substitute, hval]
    rw [← heval s, ← heval t]
    apply h L (boundedVal v)
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [heval, heval]
    exact hrels q hq
