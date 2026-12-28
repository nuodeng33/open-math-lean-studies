import TraceScalar

open Polynomial AffineLift
noncomputable section
namespace TraceCost

/-- Asymmetric endpoint conditions give Pascal's rule for
the top coefficient. -/
def Endpoint (a b : ℕ) (p : ℤ[X]) : Prop :=
  X^(a+1) ∣ p ∧ (X-1)^(b+1) ∣ p-1 ∧ p.natDegree ≤ a+b+1 ∧
    p.coeff (a+b+1) = (-1:ℤ)^b * (Nat.choose (a+b) a : ℤ)

theorem first (b : ℕ) : Endpoint 0 b (1-(1-X)^(b+1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [pow_one]
    simpa using ((dvd_iff_isRoot (p := (1-(1-X)^(b+1) : ℤ[X]))
      (a := 0)).mpr (by simp [IsRoot]))
  · rw [sub_right_comm,sub_self,zero_sub,dvd_neg,
      show (1-X : ℤ[X]) = -(X-1) by ring,neg_pow]
    exact dvd_mul_left _ _
  · have h := natDegree_sub_le (1 : ℤ[X]) ((1-X)^(b+1))
    rw [natDegree_one,natDegree_pow,flip_degree] at h
    omega
  · have he : (1-X : ℤ[X]).leadingCoeff = -1 := by
      rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree (by simp)),leadingCoeff_X]
    have hb : ((1-X : ℤ[X])^(b+1)).natDegree = b+1 := by
      rw [natDegree_pow,flip_degree,mul_one]
    have ha := coeff_natDegree (p := (1-X : ℤ[X])^(b+1))
    rw [hb,leadingCoeff_pow,he] at ha
    rw [zero_add,coeff_sub,ha,pow_succ,Nat.choose_zero_right]
    simp [coeff_one]

theorem last (a : ℕ) : Endpoint a 0 (X^(a+1)) := by
  refine ⟨dvd_refl _,?_,?_,?_⟩
  · rw [pow_one]
    have h : (X : ℤ[X])-1 = X-C (1:ℤ) := by rw [map_one]
    rw [h,dvd_iff_isRoot]
    simp [IsRoot]
  · rw [natDegree_X_pow]
  · simp [coeff_X_pow]

theorem blend {a b : ℕ} {f g : ℤ[X]} (hf : Endpoint a (b+1) f)
    (hg : Endpoint (a+1) b g) :
    Endpoint (a+1) (b+1) (X*f - (X-1)*g) := by
  obtain ⟨f0,f1,fd,fc⟩ := hf
  obtain ⟨g0,g1,gd,gc⟩ := hg
  refine ⟨?_,?_,?_,?_⟩
  · apply dvd_sub _ (dvd_mul_of_dvd_right g0 _)
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) f0
  · rw [show X*f-(X-1)*g-1 = X*(f-1)-(X-1)*(g-1) by ring]
    apply dvd_sub (dvd_mul_of_dvd_right f1 _) _
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) g1
  · have h := natDegree_sub_le (X*f) ((X-1)*g)
    have ha := natDegree_mul_le (p := X) (q := f)
    have hb := natDegree_mul_le (p := X-1) (q := g)
    have hv := natDegree_sub_le (X : ℤ[X]) 1
    rw [natDegree_X] at ha
    rw [natDegree_X,natDegree_one] at hv
    omega
  · have e : a+1+(b+1) = a+(b+1)+1 := by omega
    have e' : a+(b+1)+1 = a+1+b+1 := by omega
    rw [sub_mul,one_mul,coeff_sub,coeff_sub,coeff_X_mul,coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < a+1+(b+1)+1),e,fc,
      e',gc,show a+1+b+1 = (a+(b+1)).succ by omega,Nat.choose_succ_succ,
      Nat.cast_add,show a+1+b = a+(b+1) by omega,pow_succ]
    ring

theorem endpoints (a b : ℕ) : ∃ p, Endpoint a b p := by
  induction a generalizing b with
  | zero => exact ⟨_, first b⟩
  | succ a ha =>
    induction b with
    | zero => exact ⟨_, last (a+1)⟩
    | succ b hb =>
      obtain ⟨f,hf⟩ := ha (b+1)
      obtain ⟨g,hg⟩ := hb
      exact ⟨_,blend hf hg⟩

theorem hermite_lead (q : ℕ) :
    (hermite q).leadingCoeff = (-1:ℤ)^q * (Nat.choose (2*q) q : ℤ) := by
  obtain ⟨p,ha,hb,hc,hd⟩ := endpoints q q
  have he := Jets.unique_short (q := q) (f := p) ⟨ha,hb⟩ (by omega)
  rw [he,← two_mul,← hermite_degree,coeff_natDegree] at hd
  exact hd

theorem binomial_law (q : ℕ) :
    ((q:ℤ)+1) * (scalar (q+1)).leadingCoeff =
      (-1:ℤ)^q * (Nat.choose (2*q) q : ℤ) := by
  have h := congrArg leadingCoeff (scalar_derivative q)
  rw [leadingCoeff_derivative,scalar_degree (Nat.succ_pos _),leadingCoeff_mul,
    leadingCoeff_C,hermite_lead] at h
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  rw [← h]
  push_cast
  ring

end TraceCost
end
