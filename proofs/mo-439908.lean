import OMAStatements.S_mo_439908
import Mathlib

open Matrix OMA.S_mo_439908

theorem OMA.solution : type_of% @OMA.S_mo_439908.main := by
  constructor
  · rintro ⟨f, hf, h⟩
    have he := hf (h 1)
    norm_num at he
  intro K V E _ src dst n m
  dsimp only
  let d := fun v => Fin (n v)
  let c := fun v => Fin (m v)
  let big := fun v => d v ⊕ c v
  let ι : Coords src dst d → Coords src dst big :=
    fun q => ⟨q.1, Sum.inl q.2.1, Sum.inl q.2.2⟩
  let trim (N : Rep K src dst big) : Rep K src dst d :=
    fun e i j => N e (.inl i) (.inl j)
  have htrim (M : Rep K src dst d) : trim (pad M) = M := rfl
  refine ⟨Function.LeftInverse.injective htrim, ?_, ?_⟩
  · intro M g
    funext e
    simp [pad, padBase, Matrix.fromBlocks_multiply]
  · intro S
    let T : Set (MvPolynomial (Coords src dst big) K) :=
      MvPolynomial.rename ι '' S ∪ MvPolynomial.X '' (Set.range ι)ᶜ
    refine ⟨T, ?_⟩
    have hrename (N : Rep K src dst big) (p : MvPolynomial (Coords src dst d) K) :
        MvPolynomial.eval (point N) (MvPolynomial.rename ι p) =
          MvPolynomial.eval (point (trim N)) p :=
      MvPolynomial.eval_rename ι (point N) p
    ext N
    constructor
    · rintro ⟨M, hM, rfl⟩ p (hp | hp)
      · obtain ⟨q, hq, rfl⟩ := hp
        rw [hrename, htrim]
        exact hM q hq
      · obtain ⟨⟨e, i, j⟩, hnot, rfl⟩ := hp
        rw [MvPolynomial.eval_X]
        cases i <;> cases j
        · exact (hnot ⟨⟨e, _, _⟩, rfl⟩).elim
        all_goals rfl
    · intro hN
      have hM : trim N ∈ zeros S :=
        fun p hp => (hrename N p).symm.trans (hN _ (Or.inl ⟨p, hp, rfl⟩))
      refine ⟨trim N, hM, ?_⟩
      funext e
      ext i j
      have hz (q : Coords src dst big) (hq : q ∉ Set.range ι) : point N q = 0 := by
        simpa only [MvPolynomial.eval_X] using hN _ (Or.inr ⟨q, hq, rfl⟩)
      cases i <;> cases j
      · rfl
      all_goals
        apply Eq.symm
        apply hz ⟨e, _, _⟩
        rintro ⟨⟨e', i', j'⟩, h⟩
        cases h
