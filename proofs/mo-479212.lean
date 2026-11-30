import OMAStatements.S_mo_479212
import Mathlib

open OMA.S_mo_479212

theorem OMA.solution : type_of% @OMA.S_mo_479212.main := by
  intro d f _ _
  constructor
  · rintro ⟨v, K, F, hv, F0, F1, hF⟩
    have hzero x : F 0 x = x := congrFun F0 x
    refine ⟨F, K, F0, F1, ?_, fun x => (hF 0 x).differentiableAt, ?_⟩
    · intro s t x
      have ha (u : ℝ) : HasDerivAt (fun z => F (z + t) x) (v (F (u + t) x)) u :=
        HasDerivAt.comp_add_const u t (hF (u + t) x)
      have hb (u : ℝ) : HasDerivAt (fun z => F z (F t x)) (v (F u (F t x))) u :=
        hF u (F t x)
      have he := ODE_solution_unique_univ (v := fun _ => v) (s := fun _ => Set.univ)
        (K := K) (t₀ := 0) (fun _ => hv.lipschitzOnWith)
        (fun u => ⟨ha u, Set.mem_univ _⟩) (fun u => ⟨hb u, Set.mem_univ _⟩)
        (by simp [hzero])
      exact congrFun he s
    · suffices heq : (fun x => deriv (fun t => F t x) 0) = v by rwa [heq]
      funext x
      rw [(hF 0 x).deriv, hzero]
  · rintro ⟨F, K, F0, F1, hgroup, hd, hLip⟩
    refine ⟨_, K, F, hLip, F0, F1, ?_⟩
    intro t x
    have hsame : (fun s => F (s - t) (F t x)) = fun s => F s x := by
      funext s
      rw [← hgroup, sub_add_cancel]
    rw [← hsame]
    exact (HasDerivAt.comp_sub_const t t (by simpa only [sub_self] using (hd (F t x)).hasDerivAt) :
      HasDerivAt (fun s => F (s - t) (F t x)) _ t)
