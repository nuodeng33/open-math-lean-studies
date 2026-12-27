import SecondPoleLinkPeakExtraTenPair

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Ten
noncomputable section
set_option maxHeartbeats 1750000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {t c s r p g a : K}

variable {X : K}

def Row (v : Valuation K Γ) (t c s r g X : K) : Prop :=
  ∃ O L D N C E U V B J Z W : K,
    v O≤1 ∧ v L≤1 ∧ v D≤1 ∧ v N≤1 ∧ v C≤1 ∧ v E≤1 ∧
    v U≤1 ∧ v V≤1 ∧ v B≤1 ∧ v J≤1 ∧ v Z≤1 ∧ v W≤1 ∧
    0=O+t*L+t^2*D+t^3*N+c*C+c*t*E+s*(U+t*B)+r*(V+t*J)+s*r*Z+s*r*t*W-s^2*g-3*t^2*X

theorem Row.strict (h : Row v t c s r g X) {d : Γ}
    (one : 1<d) (t₁ : v t<d) (t₂ : v t^2<d) (t₃ : v t^3<d)
    (c₁ : v c<d) (c₂ : v c*v t<d) (s₁ : v s<d) (s₂ : v s*v t<d)
    (r₁ : v r<d) (r₂ : v r*v t<d) (p₁ : v s*v r<d) (p₂ : v s*v r*v t<d) :
    v (s^2*g+3*t^2*X)<d := by
  obtain ⟨O,L,D,N,C,E,U,V,B,J,Z,W,o,l,b,n,k,e,u,m,y,j,z,w,eq⟩ := h
  rw [show s^2*g+3*t^2*X=O+t*L+t^2*D+t^3*N+c*C+c*t*E+(s*U+s*t*B)+
        (r*V+r*t*J)+s*r*Z+s*r*t*W by linear_combination eq]
  have q {x a : K} (hx : v x<d) (ha : v a≤1) : v (x*a)<d :=
    (right (x:=x) le_rfl ha).trans_lt hx
  exact v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
    (v.map_add_lt (v.map_add_lt (v.map_add_lt (o.trans_lt one) (q t₁ l))
      (q (by rwa [map_pow]) b)) (q (by rwa [map_pow]) n)) (q c₁ k))
      (q (by rwa [map_mul]) e))
      (v.map_add_lt (q s₁ u) (q (by rwa [map_mul]) y)))
      (v.map_add_lt (q r₁ m) (q (by rwa [map_mul]) j)))
      (q (by rwa [map_mul]) z)) (q (by rwa [map_mul,map_mul]) w)

theorem Row.large (h : Row v t c s r g X) (three : v 3=1)
    (big : 1<v s) (lt : v t<v s) (sq : v t^2≤v s) (hc : v c≤v s)
    (hr : v r≤1) (hx : v X<v s) : v g<1 := by
  have p := zero_lt_one.trans big
  have high : v s<v s^2 := by rw [pow_two];exact lt_mul_of_one_lt_right p big
  have st {x : Γ} (hx : x≤v s) : x*v t<v s^2 := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_right hx zero_le).trans_lt (mul_lt_mul_of_pos_left lt p)
  have sr := mul_le_of_le_one_right (show 0≤v s from p.le) hr
  have q := h.strict (big.trans high) (lt.trans high) (sq.trans_lt high)
    (by rw [pow_succ];exact st sq) (hc.trans_lt high) (st hc) high (st le_rfl)
    ((hr.trans big.le).trans_lt high) (st (hr.trans big.le)) (sr.trans_lt high) (st sr)
  have tiny : v (3*t^2*X)<v s^2 := by
    rw [map_mul,map_mul,map_pow,three,one_mul,pow_two (v s)]
    exact (mul_le_mul_of_nonneg_right sq zero_le).trans_lt (mul_lt_mul_of_pos_left hx p)
  have e := v.map_sub_lt q tiny
  rw [add_sub_cancel_right,map_mul,map_pow] at e
  exact (mul_lt_mul_iff_right₀ (pow_pos p 2)).mp (e.trans_eq (mul_one _).symm)

theorem Row.linear (h : Row v t c s r g r) (three : v 3=1)
    (big : 1<v t) (small : v s<1) (hc : v c≤v t) (hg : v g≤1)
    (lt : v t<v r) : False := by
  have hs := (small.trans big).le
  have tp := zero_lt_one.trans big
  have rp := tp.trans lt
  have p2 := pow_pos tp 2
  have h2 : v t<v t^2 := by rw [pow_two];exact lt_mul_of_one_lt_right tp big
  have h3 : v t^2<v t^2*v r := lt_mul_of_one_lt_right p2 (big.trans lt)
  have rt : v r*v t<v t^2*v r := by rw [mul_comm (v r)];exact mul_lt_mul_of_pos_right h2 rp
  have rLess : v r<v t^2*v r := (lt_mul_of_one_lt_right rp big).trans rt
  have hq : v t^3<v t^2*v r := by rw [pow_succ];exact mul_lt_mul_of_pos_left lt p2
  have sr := mul_le_mul_of_nonneg_right hs rp.le
  have st {x : Γ} (hx : x≤v t) : x*v t<v t^2*v r := by
    refine lt_of_le_of_lt ?_ h3
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hx tp.le
  have p : v s*v r*v t<v t^2*v r := by
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left rp.le small.le) tp.le).trans_lt rt
  have q := h.strict ((big.trans h2).trans h3) (h2.trans h3) h3 hq
    (hc.trans_lt (h2.trans h3)) (st hc) (hs.trans_lt (h2.trans h3)) (st hs) rLess rt
    (sr.trans_lt (mul_lt_mul_of_pos_right h2 rp)) p
  have m : v (s^2*g)<v t^2*v r := by
    apply lt_of_le_of_lt _ h3
    exact right (by rw [map_pow];exact pow_le_pow_left₀ zero_le hs _) hg
  have a := v.map_sub_lt q m
  rw [add_sub_cancel_left,map_mul,map_mul,map_pow,three,one_mul] at a
  exact lt_irrefl _ a

#print axioms Row
#print axioms Row.strict
#print axioms Row.large
#print axioms Row.linear
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Ten
