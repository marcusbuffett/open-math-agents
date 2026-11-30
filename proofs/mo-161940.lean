import OMAStatements.S_mo_161940
import Mathlib

open OMA.S_mo_161940

theorem OMA.solution : type_of% @OMA.S_mo_161940.main := by
  intro G _ S A u v
  let H := (cayley S).induce A
  change H.edist u v = _
  have toWord {u v : A} (p : H.Walk u v) :
      ∃ w : List G, stays S A u w ∧ (u : G) * w.prod = v ∧ w.length = p.length := by
    induction p with
    | @nil a => exact ⟨[], a.property, by simp, rfl⟩
    | @cons u m v h p ih =>
      obtain ⟨w, hstay, hprod, hlen⟩ := ih
      have hstep : Letter S ((u : G)⁻¹ * (m : G)) := h
      refine ⟨((u : G)⁻¹ * (m : G)) :: w, ⟨u.property, hstep, ?_⟩, ?_, ?_⟩
      · simpa using hstay
      · simpa [mul_assoc] using hprod
      · simp [hlen]
  have toWalk (w : List G) (u v : A) (hs : stays S A u w) (hp : (u : G) * w.prod = v) :
      ∃ p : H.Walk u v, p.length = w.length := by
    induction w generalizing u v with
    | nil =>
      have huv : u = v := Subtype.ext (by simpa using hp)
      subst v
      exact ⟨.nil, rfl⟩
    | cons s w ih =>
      have hm : (u : G) * s ∈ A := by
        cases w with
        | nil => exact hs.2.2
        | cons t w => exact hs.2.2.1
      let m : A := ⟨(u : G) * s, hm⟩
      have he : H.Adj u m := by
        change Letter S ((u : G)⁻¹ * ((u : G) * s))
        simpa using hs.2.1
      obtain ⟨p, hlen⟩ := ih m v hs.2.2 (by simpa [m, mul_assoc] using hp)
      exact ⟨.cons he p, by simp [hlen]⟩
  rw [SimpleGraph.edist_eq_sInf]
  congr 1
  ext n
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨w, hs, hp, hlen⟩ := toWord p
    exact ⟨w, hs, hp, by simpa only using congrArg (fun k : ℕ => (k : ℕ∞)) hlen⟩
  · rintro ⟨w, hs, hp, rfl⟩
    obtain ⟨p, hlen⟩ := toWalk w u v hs hp
    exact ⟨p, by simpa only using congrArg (fun k : ℕ => (k : ℕ∞)) hlen⟩
