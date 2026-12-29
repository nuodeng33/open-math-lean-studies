import WallCompress

noncomputable section
open PowerSeries
namespace FourTests

variable {e : ℕ} {t : PS}

theorem exists_input (ht : t.order = ↑e) (h : Wall)
    {p q r s : ℕ} (hsum : p+q+r+s = e) :
    ∃ a : Arc, a.y = C (number h)*t ∧ a.xyz = t^5 ∧
      a.x₁.order = ↑(e+p) ∧ a.x₂.order = ↑(e+q) ∧
      a.x₃.order = ↑(e+r) ∧ a.x₄.order = ↑(e+s) := by
  have h0 : t ≠ 0 := by
    intro hz
    rw [hz, order_zero] at ht
    exact ENat.natCast_ne_top e ht.symm
  have hd : order (divXPowOrder t) = 0 := by
    apply eq_bot_iff.mpr
    exact order_le 0 (by
      rw [coeff_zero_eq_constantCoeff]
      exact mt constantCoeff_divXPowOrder_eq_zero_iff.mp h0)
  have he : X ^ e * divXPowOrder t = t := by
    have hl := X_pow_order_mul_divXPowOrder (f := t)
    rwa [ht, ENat.toNat_natCast] at hl
  refine ⟨⟨C (number h)*t, t*X^p, t*X^q, t*X^r, t*X^s*divXPowOrder t⟩,
    rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change t*X^p * (t*X^q) * (t*X^r) * (t*X^s*divXPowOrder t) = _
    calc
      _ = t^4 * (X^(p+q+r+s)*divXPowOrder t) := by simp only [pow_add]; ring
      _ = _ := by rw [hsum, he]; ring
  all_goals simp only [order_mul, ht, hd, order_X_pow, Nat.cast_add, add_zero]

theorem cap_le {k p : ℕ} {x : PS} (hx : x.order = ↑p)
    (h : k ≤ 91*p) : (k : ℕ∞) ≤ (x^91).order := by
  rw [pwr hx]
  exact ENat.natCast_le_natCast.mpr h

theorem middle_value (e p q r s : ℕ) (hsum : p+q+r+s=e) (h i : Wall) :
    ((expense e (e+p) (e+q) (e+r) (e+s) + 3*e +
      terms (e+p) (e+q) (e+r) (e+s) h i : ℕ) : ℤ)
        = target e h (p-q) (r-s) i := by
  rw [Nat.cast_add, t_eval]
  unfold expense target payoff
  simp only [min_eq_left (Nat.le_add_right _ _), Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul,
    add_sub_add_left_eq_sub]
  have hh : (p:ℤ)+q+r+s = e := by omega
  linarith only [hh]

theorem zero_bad_branch (a : Arc) (h i j : Wall) (hy : a.y = C (number h)*t)
    (hj : j ≠ h) : (a.mono t j i).order = ⊤ := by
  rw [Arc.mono, hy, other_mark t hj]
  simp

theorem realize (ht : t.order = ↑e) (he : 0 < e) (h : Wall)
    {u v : ℤ} (hs : |u|+|v| = (e:ℤ)) :
    ∃ (a : Arc) (q : Wall → ℕ), a.valid t q ∧ ∀ i, (q i : ℤ) = target e h u v i := by
  obtain ⟨p,l,r,s,hsum,hu,hv⟩ : ∃ p l r s : ℕ,
      p+l+r+s=e ∧ (p:ℤ)-l=u ∧ (r:ℤ)-s=v := by
    refine ⟨u.toNat, (-u).toNat, v.toNat, (-v).toNat, ?_⟩
    simp only [abs_eq_max_neg] at hs
    omega
  obtain ⟨a,hy,hx,h1,h2,h3,h4⟩ := exists_input ht h hsum
  have hy' : a.y.order = ↑e := by
    have hne : number h ≠ 0 := by cases h <;> norm_num [number]
    rw [hy, order_eq_nat]
    constructor
    · rw [coeff_C_mul]
      exact mul_ne_zero hne (order_eq_nat.mp ht).1
    · intro i hi
      rw [coeff_C_mul, (order_eq_nat.mp ht).2 i hi, mul_zero]
  let Q := fun i => expense e (e+p) (e+l) (e+r) (e+s) + 3*e +
    terms (e+p) (e+l) (e+r) (e+s) h i
  have hh (i : Wall) : (Q i : ℤ) = target e h u v i := by
    rw [← hu, ← hv]
    exact middle_value e p l r s hsum h i
  refine ⟨a,Q,⟨?_,?_⟩,hh⟩
  · rw [Arc.starts,hy',h1,h2,h3,h4]
    have one (n : ℕ) (hn : 0 < n) : (1:ℕ∞) ≤ n := ENat.natCast_le_natCast.mpr (show 1 ≤ n by omega)
    exact ⟨one _ he,one _ (by omega),one _ (by omega),one _ (by omega),one _ (by omega)⟩
  · intro i
    have hl := (bounded_payoff (h := h) hs.le i).2
    rw [← hh] at hl
    refine ⟨?_,?_,cap_le ht (by omega),cap_le hy' (by omega),
        cap_le h1 (by omega),cap_le h2 (by omega),cap_le h3 (by omega),cap_le h4 (by omega)⟩
    · intro j
      by_cases hj : j = h
      · subst j
        have hm : (mark t a.y h).order = ↑(3*e) := by rw [hy]; exact own_mark ht h
        rw [measured ht h1 h2 h3 h4 hm i]
      · rw [zero_bad_branch a h i j hy hj]
        simp
    · simp [hx]

end FourTests
