import HermitePole

open Polynomial AffineLift
noncomputable section
namespace TraceCost

/-- The distinguished scalar is obtained by doubling and subtracting
the rank term before reducing the polynomial. -/
def line : ℤ[X] := X + X - 1

def scalar (q : ℕ) : ℤ[X] := (line * hermite q) %ₘ block (q+1)

theorem line_degree : line.natDegree ≤ 1 := by
  have ha := natDegree_add_le (X : ℤ[X]) X
  have hb := natDegree_sub_le (X + X : ℤ[X]) 1
  rw [natDegree_X] at ha
  rw [natDegree_one] at hb
  unfold line
  omega

theorem scalar_short (q : ℕ) : (scalar q).natDegree ≤ 2*q + 1 := by
  have hs : block (q+1) ≠ 1 := by
    intro he
    have h := block_degree (q+1)
    rw [he,natDegree_one] at h
    omega
  have h := natDegree_modByMonic_lt (line * hermite q) (block_monic (q+1)) hs
  rw [block_degree] at h
  unfold scalar
  omega

theorem scalar_mod (q : ℕ) : block (q+1) ∣ line * hermite q - scalar q :=
  ⟨_,sub_eq_iff_eq_add'.mpr (modByMonic_add_div _ _).symm⟩

theorem scalar_jets (q : ℕ) :
    X^(q+1) ∣ scalar q ∧ (X-1)^(q+1) ∣ scalar q - line := by
  have h := hermite_jets q
  obtain ⟨u,hu⟩ := scalar_mod q
  rw [show scalar q = line * hermite q - block (q+1) * u by rw [← hu]; ring]
  constructor
  · exact dvd_sub (dvd_mul_of_dvd_right h.1 line)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · rw [sub_right_comm,show line * hermite q - line = line * (hermite q - 1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h.2 line)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem reflect_div {a b : ℤ[X]} {n : ℕ} (h : a^n ∣ b) :
    (a.comp (1-X))^n ∣ b.comp (1-X) := by
  obtain ⟨u,rfl⟩ := h
  rw [mul_comp,pow_comp]
  exact dvd_mul_right _ _

theorem reflect_neg {a b : ℤ[X]} {n : ℕ} (h : (-a)^n ∣ b) : a^n ∣ b := by
  rw [neg_pow] at h
  exact dvd_trans (dvd_mul_left _ _) h

theorem flip_degree : (1-X : ℤ[X]).natDegree = 1 := by
  rw [natDegree_sub_eq_right_of_natDegree_lt (by simp),natDegree_X]

theorem reflection (q : ℕ) : (scalar q).comp (1-X) = scalar q - line := by
  obtain ⟨h₀,h₁⟩ := scalar_jets q
  have d₀ := reflect_div h₀
  rw [X_comp,show (1-X : ℤ[X])^(q+1) = (-(X-1))^(q+1) by ring] at d₀
  have d₁ := reflect_div h₁
  rw [sub_comp,one_comp,X_comp,show (1-X-1 : ℤ[X]) = -X by ring,
    sub_comp,show line.comp (1-X) = -line by
      simp only [line,sub_comp,add_comp,one_comp,X_comp];ring] at d₁
  have hd : block (q+1) ∣ (scalar q).comp (1-X) - (scalar q - line) := by
    apply (block_coprime _ _).mul_dvd
    · rw [show (scalar q).comp (1-X) - (scalar q - line) =
        ((scalar q).comp (1-X) - -line) - scalar q by ring]
      exact dvd_sub (reflect_neg d₁) h₀
    · exact dvd_sub (reflect_neg d₀) h₁
  by_contra hn
  have ha := natDegree_le_of_dvd hd (sub_ne_zero.mpr hn)
  rw [block_degree] at ha
  have hb := natDegree_sub_le ((scalar q).comp (1-X)) (scalar q - line)
  rw [natDegree_comp,flip_degree,mul_one] at hb
  have hc := natDegree_sub_le (scalar q) line
  have he := line_degree
  have hf := scalar_short q
  omega

theorem scalar_upper {q : ℕ} (hq : 0 < q) : (scalar q).natDegree ≤ 2*q := by
  have h := scalar_short q
  by_contra! hl
  have he : (scalar q).natDegree = 2*q+1 := by omega
  have hg := line_degree
  have ha : line.natDegree < (scalar q).natDegree := by omega
  have hodd : Odd (scalar q).natDegree := ⟨q,he⟩
  have ht := congrArg leadingCoeff (reflection q)
  have hs : (1-X : ℤ[X]).leadingCoeff = -1 := by
    rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree (by simp)),leadingCoeff_X]
  rw [leadingCoeff_comp (by rw [flip_degree];decide),hs,hodd.neg_one_pow,
    leadingCoeff_sub_of_degree_lt (degree_lt_degree ha),mul_neg_one] at ht
  have hn : scalar q ≠ 0 := by intro e; rw [e,natDegree_zero] at he;omega
  have hm := leadingCoeff_ne_zero.mpr hn
  omega

theorem scalar_derivative (q : ℕ) :
    (scalar (q+1)).derivative = C (2:ℤ) * hermite q := by
  obtain ⟨ha,hb⟩ := scalar_jets (q+1)
  obtain ⟨hx,hy⟩ := hermite_jets q
  have hd : block (q+1) ∣ (scalar (q+1)).derivative - C (2:ℤ)*hermite q := by
    apply (block_coprime _ _).mul_dvd
    · exact dvd_sub (deriv_factor ha) (dvd_mul_of_dvd_right hx _)
    · have he := deriv_factor hb
      have he' : line.derivative = C (2:ℤ) := by simp [line,one_add_one_eq_two]
      rw [derivative_sub,he'] at he
      rw [show (scalar (q+1)).derivative - C (2:ℤ)*hermite q =
        ((scalar (q+1)).derivative - C (2:ℤ)) - C (2:ℤ)*(hermite q - 1) by ring]
      exact dvd_sub he (dvd_mul_of_dvd_right hy _)
  by_contra hn
  have ha' := natDegree_le_of_dvd hd (sub_ne_zero.mpr hn)
  rw [block_degree] at ha'
  have hb' := natDegree_sub_le (scalar (q+1)).derivative (C (2:ℤ) * hermite q)
  rw [natDegree_C_mul (by decide : (2:ℤ) ≠ 0), hermite_degree, natDegree_derivative] at hb'
  have hc := scalar_upper (q := q+1) (Nat.succ_pos _)
  omega

theorem scalar_degree {q : ℕ} (hq : 0 < q) : (scalar q).natDegree = 2*q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [Nat.succ_eq_add_one]
  have h := congrArg natDegree (scalar_derivative k)
  rw [natDegree_C_mul (by decide : (2:ℤ) ≠ 0),hermite_degree,natDegree_derivative] at h
  omega

theorem scalar_lead {q : ℕ} (hq : 0 < q) : (scalar q).leadingCoeff ≠ 0 := by
  rw [leadingCoeff_ne_zero]
  intro h
  have e := scalar_degree hq
  rw [h,natDegree_zero] at e
  omega

theorem scalar_eval {S : Type*} [Ring S] {a p : S} {q : ℕ}
    (ha : (a*(a-1))^(q+1) = 0) (hp : Commute a p)
    (he : IsIdempotentElem p) (hn : IsNilpotent (a-p)) :
    aeval a (scalar q) = (a+a-1)*p := by
  have h := kill ha (scalar_mod q)
  rw [map_sub,map_mul,line,map_sub,map_add,aeval_X,map_one,
    ← unique_correction ha hp he hn,sub_eq_zero] at h
  exact h.symm

end TraceCost
end
