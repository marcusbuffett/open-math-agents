import OMAStatements.S_mo_486368

open OMA.S_mo_486368
open scoped BigOperators

private def trail (i : ℕ) : Cell :=
  (⟨(i / 17) % 15, Nat.mod_lt _ (by decide)⟩,
   ⟨if i / 17 % 2 = 0 then i % 17 else 16 - i % 17, by
      have : i % 17 < 17 := Nat.mod_lt _ (by decide)
      split <;> omega⟩)

private theorem trail_injective {i j : ℕ} (hi : i < 255) (hj : j < 255)
    (h : trail i = trail j) : i = j := by
  have hr := congrArg (fun c : Cell => c.1.val) h
  have hc := congrArg (fun c : Cell => c.2.val) h
  change i / 17 % 15 = j / 17 % 15 at hr
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hr
  change (if i / 17 % 2 = 0 then i % 17 else 16 - i % 17) =
    (if j / 17 % 2 = 0 then j % 17 else 16 - j % 17) at hc
  rw [hr] at hc
  split at hc <;> omega

private theorem trail_adj (i : ℕ) (hi : i < 254) :
    Adjacent (trail i) (trail (i+1)) := by
  have hi' : i / 17 < 15 := by omega
  have hj' : (i+1) / 17 < 15 := by omega
  unfold Adjacent trail
  simp only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj']
  split <;> split <;> simp only [Int.abs_eq_natAbs] <;> omega

private def body (k : ℕ) : List Cell := ((List.range (k+3)).reverse).map trail

private theorem body_succ (k : ℕ) : body (k+1) = trail (k+3) :: body k := by
  change (List.range (k+3+1)).reverse.map trail = _
  simp [List.range_succ, body]

private theorem head_cons (k : ℕ) : body k = trail (k+2) ::
    (List.range (k+2)).reverse.map trail := by
  change (List.range (k+2+1)).reverse.map trail = _
  simp [List.range_succ]

private theorem fresh (k : ℕ) (hk : k < 252) : trail (k+3) ∉ body k := by
  intro h
  obtain ⟨j, hj, he⟩ := List.mem_map.mp h
  have hlt : j < k+3 := List.mem_range.mp (List.mem_reverse.mp hj)
  have := trail_injective (i := j) (j := k+3) (by omega) (by omega) he
  omega

private def stateAfter (k : ℕ) : State :=
  (body k, if k < 252 then some (trail (k+3)) else none)

private theorem apple_after (k : ℕ) (hk : k ≤ 252) :
    AppleFor (stateAfter k).1 (stateAfter k).2 := by
  by_cases h : k < 252
  · exact Or.inr ⟨trail (k+3), if_pos h, fresh k h⟩
  · have he : k = 252 := by omega
    subst k
    exact Or.inl ⟨by simp [stateAfter, body], (by simp [stateAfter])⟩

private theorem harvest (k : ℕ) (hk : k < 252) : Move (stateAfter k) (stateAfter (k+1)) := by
  have ha := apple_after (k+1) (by omega)
  have hf := fresh k hk
  change AppleFor (body (k+1)) _ at ha
  rw [body_succ, head_cons] at ha
  rw [head_cons] at hf
  unfold stateAfter
  rw [if_pos hk, body_succ, head_cons]
  exact Move.eat (trail_adj (k+2) (by omega)) hf ha

private theorem finishFrom (remaining k : ℕ) (h : k + remaining = 252) :
    Runs remaining (stateAfter k) (stateAfter 252) := by
  induction remaining generalizing k with
  | zero =>
    have he : k = 252 := by omega
    subst k
    exact Runs.nil _
  | succ n ih =>
    exact Runs.cons (harvest k (by omega)) (ih (k+1) (by omega))

private theorem wins : WinsIn 252 := by
  refine ⟨stateAfter 0, stateAfter 252, ?_, finishFrom 252 0 rfl, ?_, ?_⟩
  · refine ⟨trail 2, trail 1, trail 0, rfl, ?_, ?_, ?_, apple_after 0 (by decide)⟩
    · exact trail_adj 1 (by decide) |> fun h => by
        unfold Adjacent at h ⊢
        simpa [abs_sub_comm] using h
    · exact trail_adj 0 (by decide) |> fun h => by
        unfold Adjacent at h ⊢
        simpa [abs_sub_comm] using h
    · intro h
      have := trail_injective (by decide) (by decide) h
      omega
  · change (body 252).Nodup
    unfold body
    refine List.Nodup.map_on ?_ (List.nodup_reverse.mpr List.nodup_range)
    intro i hi j hj hij
    exact trail_injective (List.mem_range.mp (List.mem_reverse.mp hi))
      (List.mem_range.mp (List.mem_reverse.mp hj)) hij
  · simp [stateAfter, body]

private theorem moves_bound {n : ℕ} {s t : State} (h : Runs n s t) :
    t.1.length ≤ s.1.length + n := by
  induction h with
  | nil => simp
  | cons hmove _ ih =>
    cases hmove <;> simp [List.length_dropLast] at ih ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_486368.main := by
  refine ⟨wins, ?_⟩
  rintro n ⟨s, t, ⟨x, y, z, hstart, _⟩, hruns, _, hwin⟩
  have h := moves_bound hruns
  rw [hstart, hwin] at h
  simp at h
  omega
