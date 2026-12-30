import KSFullSigmaPositive

namespace KSDegree
open Complex KSSeed
noncomputable section

structure Line where
  F : Period → Pair → ℂ
  unit : ∀ a z, F a z ≠ 0
  cont : ∀ a, Continuous (F a)
  add : ∀ a b z, F (a+b) z = F a (z+displacement b)*F b z

namespace Line
variable (L : Line)

def logF (a : Period) : Pair → ℂ := Classical.choose (logarithm _ (L.cont a) (L.unit a))

theorem logCont (a : Period) : Continuous (L.logF a) :=
  (Classical.choose_spec (logarithm _ (L.cont a) (L.unit a))).1

theorem expLog (a : Period) (z : Pair) : Complex.exp (L.logF a z) = L.F a z :=
  (Classical.choose_spec (logarithm _ (L.cont a) (L.unit a))).2 z

def cross (a b : Period) (g h : Pair → ℂ) (x : Pair) :=
  g (x+displacement b)-g x-(h (x+displacement a)-h x)

theorem crossInteger (a b : Period) :
    ∃ n : ℤ, ∀ x, cross a b (L.logF a) (L.logF b) x = c*n := by
  have p (x : Pair) : Complex.exp (cross a b (L.logF a) (L.logF b) x) = 1 := by
    simp only [cross,Complex.exp_sub,L.expLog]
    have h : L.F a (x+displacement b)*L.F b x = L.F b (x+displacement a)*L.F a x := by
      rw [←L.add,add_comm,L.add]
    field_simp [L.unit]
    exact h.trans (mul_comm _ _)
  have h := L.logCont a
  have k := L.logCont b
  have e : Continuous (cross a b (L.logF a) (L.logF b)) := by unfold cross;fun_prop
  obtain ⟨n,t⟩ := Complex.exp_eq_one_iff.mp (p 0)
  exact ⟨n,fun x => (sameLogGap _ e p x 0).trans (t.trans (mul_comm _ _))⟩

def D (a b : Period) : ℤ := Classical.choose (L.crossInteger a b)

theorem crossD (a b : Period) (x : Pair) :
    cross a b (L.logF a) (L.logF b) x = c*L.D a b :=
  Classical.choose_spec (L.crossInteger a b) x

theorem logChange (a : Period) {g : Pair → ℂ} (hg : Continuous g)
    (e : ∀ z, Complex.exp (g z) = L.F a z) (u v : Pair) :
    g u-g v = L.logF a u-L.logF a v := by
  have h := L.logCont a
  have p : ∀ z, Complex.exp (g z-L.logF a z) = 1 := by
    intro z
    rw [Complex.exp_sub,e,L.expLog,div_self (L.unit a z)]
  have t := sameLogGap _ (hg.sub h) p u v
  simp only [Pi.sub_apply] at t
  linear_combination t

theorem direction (a b : Period) {g h : Pair → ℂ}
    (hg : Continuous g) (hh : Continuous h)
    (e : ∀ z, Complex.exp (g z) = L.F a z) (k : ∀ z, Complex.exp (h z) = L.F b z)
    (x : Pair) :
    cross a b g h x = c*L.D a b := by
  rw [cross,L.logChange a hg e,L.logChange b hh k]
  exact L.crossD a b x

theorem cancelD {a b : ℤ} (h : c*a = c*b) : a = b :=
  Int.cast_injective (α:=ℂ) (mul_left_cancel₀ nz h)

theorem skew (a b : Period) : L.D a b = -L.D b a := by
  apply cancelD
  rw [Int.cast_neg,mul_neg,←L.crossD a b 0,←L.crossD b a 0,cross,cross]
  abel

theorem addD (a b d : Period) : L.D (a+b) d = L.D a d + L.D b d := by
  let f := fun x => L.logF a (x+displacement b)+L.logF b x
  have m : Continuous f := (L.logCont a |>.comp (continuous_id.add continuous_const)).add (L.logCont b)
  have p (x : Pair) : Complex.exp (f x) = L.F (a+b) x := by
    rw [show f x = _+_ from rfl,Complex.exp_add,L.expLog,L.expLog,L.add]
  apply cancelD
  rw [Int.cast_add,mul_add,←L.direction _ _ m (L.logCont d) p (L.expLog d) 0,
    ←L.crossD a d (0+displacement b),←L.crossD b d 0]
  simp only [cross,f,displace,zero_add,←add_assoc,add_comm (displacement d) (displacement b),
    add_comm (displacement a) (displacement b)]
  abel

theorem addRight (a b d : Period) : L.D a (b+d) = L.D a b + L.D a d := by
  rw [L.skew a,L.addD,L.skew b a,L.skew d a]
  abel

theorem zeroD (a : Period) : L.D a a = 0 := by
  have t := L.skew a a
  omega

theorem negD (a b : Period) : L.D (-a) b = -L.D a b := by
  have t := L.addD (-a) a b
  rw [neg_add_cancel] at t
  have u := L.addD 0 0 b
  rw [zero_add] at u
  omega

theorem negRight (a b : Period) : L.D a (-b) = -L.D a b := by
  rw [L.skew a,L.negD,L.skew b a]
  abel

end Line
end
end KSDegree