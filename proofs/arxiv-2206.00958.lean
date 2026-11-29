import OMAStatements.S_arxiv_2206_00958

open OMA.S_arxiv_2206_00958

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00958.main := by
  intro L _ _ _ k l _ _ hcard hg a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ hapn
  classical
  obtain ⟨g, hgord⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Lˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, hcard] at hgord
  let m := 2 ^ k.gcd l - 1
  have hm : 1 < m := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ k.gcd l by omega)
    dsimp [m]
    omega
  have hdivl : m ∣ orderOf g := hgord ▸ Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.gcd_dvd_right k l)
  have hdivk : m ∣ 2 ^ k - 1 := Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.gcd_dvd_left k l)
  let r := g ^ (orderOf g / m)
  have hr : orderOf r = m :=
    orderOf_pow_orderOf_div (orderOf_pos g).ne' hdivl
  let z : L := r
  have hz₀ : z ≠ 0 := r.ne_zero
  have hz₁ : z ≠ 1 := by
    intro he
    have hr₁ : r = 1 := Units.ext he
    rw [hr₁, orderOf_one] at hr
    omega
  have hz : z ^ (2 ^ k) = z := by
    have hpow : r ^ (2 ^ k - 1) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hr ▸ hdivk)
    have hk : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
    rw [show 2 ^ k = 2 ^ k - 1 + 1 by omega, pow_succ]
    change (↑r : L) ^ (2 ^ k - 1) * ↑r = ↑r
    rw [← Units.val_pow_eq_pow_val, hpow]
    simp
  have hf (a b c d y : L) (hy : y ^ (2 ^ k) = y) :
      biprojectiveCoordinate (2 ^ k) a b c d (0, y + 1) -
        biprojectiveCoordinate (2 ^ k) a b c d (0, y) = d := by
    have hpow : (y + 1) ^ (2 ^ k) = y + 1 := by
      rw [add_pow_char_pow, hy, one_pow]
    simp only [biprojectiveCoordinate, pow_succ, hpow, hy, zero_pow (by positivity : 2 ^ k ≠ 0), zero_mul, mul_zero, zero_add]
    have h2 : (2 : L) = 0 := by exact_mod_cast (CharP.cast_eq_zero L 2)
    calc
      d * ((y + 1) * (y + 1)) - d * (y * y) = d + (2 : L) * d * y := by ring
      _ = d := by rw [h2]; ring
  let F : L × L → L × L := fun x =>
    (biprojectiveCoordinate (2 ^ k) a₀ b₀ c₀ d₀ x,
      biprojectiveCoordinate (2 ^ k) a₁ b₁ c₁ d₁ x)
  let S := {x : L × L // F (x + (0, 1)) - F x = (d₀, d₁)}
  have hS : Nat.card S ≤ 2 := hapn (0, 1) (by simp [Prod.ext_iff]) (d₀, d₁)
  let p (y : L) (hy : y ^ (2 ^ k) = y) : S :=
    ⟨(0, y), Prod.ext (by simpa only [F, Prod.fst_sub, Prod.mk_add_mk, zero_add] using hf a₀ b₀ c₀ d₀ y hy)
      (by simpa only [F, Prod.snd_sub, Prod.mk_add_mk, zero_add] using hf a₁ b₁ c₁ d₁ y hy)⟩
  let e : Fin 3 → S := ![p 0 (zero_pow (by positivity)), p 1 (one_pow _), p z hz]
  have he : Function.Injective e := by
    intro i j hij
    have h := congrArg (fun s : S => s.val.2) hij
    fin_cases i <;> fin_cases j <;> simp [e, p, hz₀, hz₀.symm, hz₁, hz₁.symm] at h ⊢
  have hc := Nat.card_le_card_of_injective e he
  have hthree : 3 ≤ Nat.card S := by simpa only [Nat.card_fin] using hc
  omega
