import OMAStatements.S_mo_514164

open OMA.S_mo_514164
open scoped BigOperators

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_514164.main := by
  dsimp
  refine ⟨?_, ?_, ?_, -1, ?_, ?_⟩
  · intro h
    have hcoeff := congrArg (fun f : PairRing => f.coeff 1) h
    simp at hcoeff
  · rw [← ker_evalRingHom (X : Polynomial ℂ)]
    exact RingHom.ker_isPrime _
  · rw [show (C X - (X : PairRing)) = -(X - C X) by ring, Ideal.span_singleton_neg]
  · change (-1 : PairRing) * (X - C X) = C X - X
    ring
  · change pairMap X (C X) (-1) * pairMap (C X) (C (C X)) (-1) ≠
      pairMap X (C (C X)) (-1)
    simp only [map_neg, map_one]
    intro h
    have hh := congrArg (fun p : TripleRing => ((p.coeff 0).coeff 0).coeff 0) h
    norm_num at hh
