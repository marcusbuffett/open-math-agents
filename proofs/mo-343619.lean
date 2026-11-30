import OMAStatements.S_mo_343619

open OMA.S_mo_343619
open scoped BigOperators

private def multiplyVariables (vars : List ℕ) : Circuit :=
  vars.flatMap fun j => [(1, 0, j), (4, 0, 0)]

private def addTerm (term : ℤ × List ℕ) : Circuit :=
  (0, term.1, 0) :: (multiplyVariables term.2 ++ [(2, 0, 0)])

private def compile (p : SparsePolynomial) : Circuit :=
  (0, 0, 0) :: p.flatMap addTerm

private theorem multiplyVariables_correct (x : ℕ → ℤ) (vars : List ℕ)
    (a : ℤ) (s : List ℤ) :
    (multiplyVariables vars).foldl (step x) (a :: s) =
      (a * (vars.map x).prod) :: s := by
  induction vars generalizing a with
  | nil => simp [multiplyVariables]
  | cons j vars ih =>
      simp only [multiplyVariables, List.flatMap_cons, List.cons_append, List.nil_append,
        List.foldl_cons, List.map_cons, List.prod_cons]
      change (multiplyVariables vars).foldl (step x) ((a * x j) :: s) = _
      rw [ih, mul_assoc]

private theorem sumTerms_correct (x : ℕ → ℤ) (p : SparsePolynomial) (a : ℤ) :
    (p.flatMap addTerm).foldl (step x) [a] = [a + evalPolynomial x p] := by
  induction p generalizing a with
  | nil => simp [evalPolynomial]
  | cons term p ih =>
      simp only [List.flatMap_cons, List.foldl_append, addTerm, List.foldl_cons]
      change (p.flatMap addTerm).foldl (step x)
        (step x ((multiplyVariables term.2).foldl (step x) [term.1, a]) (2, 0, 0)) = _
      rw [multiplyVariables_correct]
      change (p.flatMap addTerm).foldl (step x)
        [a + term.1 * (term.2.map x).prod] = _
      simp [ih, evalPolynomial, add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_343619.main := by
  refine ⟨compile, ?_, ?_⟩
  · have vars : Primrec multiplyVariables :=
      Primrec.list_flatMap Primrec.id
        ((Primrec.list_cons.comp
          ((Primrec.const 1).pair ((Primrec.const 0).pair Primrec.id))
          (Primrec.const [(4, 0, 0)])).comp Primrec.snd).to₂
    have term : Primrec addTerm :=
      Primrec.list_cons.comp
        ((Primrec.const 0).pair (Primrec.fst.pair (Primrec.const 0)))
        (Primrec.list_append.comp (vars.comp Primrec.snd) (Primrec.const [(2, 0, 0)]))
    have compiled : Primrec compile :=
      Primrec.list_cons.comp (Primrec.const (0, 0, 0))
        (Primrec.list_flatMap Primrec.id (term.comp Primrec.snd).to₂)
    exact compiled.to_comp
  · intro p
    simp only [compile, List.foldl_cons]
    change (∃ x, evalPolynomial x p = 0) ↔
      (∃ x, (p.flatMap addTerm).foldl (step x) [0] = [0])
    simp [sumTerms_correct]
