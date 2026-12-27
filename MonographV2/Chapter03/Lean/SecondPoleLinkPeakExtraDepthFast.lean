import SecondPoleLinkPeakExtraDepthSlow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}
variable {w : Chart K} {z : K}

structure Fast (v : Valuation K Γ) (w : Chart K) : Prop where
  e : Near v (w.e/(w.δ*w.δ)) 0
  f : Near v (w.F/w.δ) (-4)
  g : Near v (w.G/w.δ) (-4)
  m : Near v (w.M/w.δ) (-24)
  d : Near v (w.D₀/(w.δ*w.δ)) 64

def cubic (a b c d x y : K) := a*y^3+b*x*y^2+c*x^2*y+d*x^3

def obstruction (x y : K) := cubic 40 60 40 8 x y

theorem cubic_near {a b c d x y a' b' c' d' x' y' : K} (a0 : Near v a a') (a1 : Near v b b')
    (a2 : Near v c c') (a3 : Near v d d') (u : Near v x x') (s : Near v y y') :
    Near v (cubic a b c d x y) (cubic a' b' c' d' x' y') := by
  have y2 := s.mul s
  have x2 := u.mul u
  have p := (a0.mul (y2.mul s)).add ((a1.mul u).mul y2)
  have q := (p.add ((a2.mul x2).mul s)).add (a3.mul (x2.mul u))
  exact q.via (by unfold cubic;ring) (by unfold cubic;ring)

variable [CharZero K]

theorem fast (r : Rows w) (b : Bounds v w) (h : v w.h<v w.δ) : Fast v w := by
  have nd := b.δn
  have s : Near v (w.h/w.δ) 0 := Near.small (by
    rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr nd)];exact h)
  have t : Rate v w w.δ := ⟨nd,s.le,by rw [div_self nd,map_one]⟩
  have l := leading r b t
  have f : Near v (w.F/w.δ) (-4) := by
    apply l.f.trans
    unfold lead
    rw [div_self nd]
    exact (((b.digit 20).mul s).sub (b.digit 4)).via (by ring) (by ring)
  have g := l.g.trans (l.f.symm.trans f)
  have m : Near v (w.M/w.δ) (-24) := by
    apply l.m.trans
    unfold mixed
    rw [div_self nd]
    exact (((b.digit 200).neg.mul s).sub (b.digit 24)).via (by ring) (by ring)
  have a : Near v (w.D₁/w.δ) 0 :=
    l.first.trans (((b.digit 320).neg.mul s).via rfl (mul_zero _))
  have n := next_order r b t l s f g a
  exact ⟨l.e,f,g,m,n.d.via rfl (by ring)⟩

theorem Fast.cross (h : Fast v w) (r : Rows w) (b : Bounds v w)
    {x y : K} (e : x=w.x*y) (hx : v x≤1) (hy : v y≤1) :
    Near v (obstruction x y) 0 := by
  have u := Near.refl hx
  have s := Near.refl hy
  have p := cubic_near (Near.of_gap (b.digit 40).neg.le b.a0)
    (Near.of_gap (b.digit 60).neg.le b.a1) (Near.of_gap (b.digit 40).neg.le b.a2)
    (Near.of_gap (b.digit 8).neg.le b.a3) u s
  have q := cubic_near (Near.of_gap (b.norm 400).le b.b0)
    (Near.of_gap (b.norm 600).le b.b1) (Near.of_gap (b.norm 400).le b.b2)
    (Near.of_gap (b.norm 80).le b.b3) u s
  have z := ((p.mul h.m).sub (q.mul h.f)).div (b.norm 64)
  refine z.symm.via (by unfold obstruction cubic;ring) ?_
  rw [e]
  unfold cubic
  have nz := b.δn
  linear_combination (norm := (field_simp;ring)) (y^3/(64*w.δ))*(w.M*r.r1-w.F*r.r3)

theorem Fast.finite (h : Fast v w) (r : Rows w) (b : Bounds v w) :
    v w.x=1 ∧ Near v (obstruction w.x 1) 0 := by
  have u : Near v 1 1 := Near.refl (map_one v).le
  have a := b.digit 40
  have m := b.digit 60
  have j := b.digit 8
  have hx : v w.x≤1 := by
    by_contra! lt
    have n := v.pos_iff.mp (zero_lt_one.trans lt)
    have y : Near v w.x⁻¹ 0 := Near.small (by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ lt)
    have cross := h.cross r b (mul_inv_cancel₀ n).symm u.le y.le
    have bad : Near v 0 8 :=
      (cross.symm.trans (cubic_near a m a j u y)).via rfl (by unfold cubic;ring)
    exact (bad.vanish rfl).ne (b.norm 8)
  have eq := h.cross r b (mul_one w.x).symm hx u.le
  refine ⟨hx.antisymm ?_,eq⟩
  by_contra! lt
  have bad : Near v 0 40 :=
    (eq.symm.trans (cubic_near a m a j (Near.small lt) u)).via rfl (by unfold cubic;ring)
  exact (bad.vanish rfl).ne (b.norm 40)

#print axioms Fast
#print axioms cubic
#print axioms obstruction
#print axioms cubic_near
#print axioms fast
#print axioms Fast.cross
#print axioms Fast.finite
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}
variable {w : Chart K} {z : K}
variable [CharZero K]

theorem Fast.forced (f : Fast v w) (r : Rows w) (b : Bounds v w) (g : Gap v w) :
    Near v w.x (-12/5) := by
  have ux := (f.finite r b).1
  have nx := v.pos_iff.mp (by rw [ux];exact zero_lt_one)
  have nd := b.δn
  have h : Near v (w.H/(w.δ*w.δ)) 0 :=
    (f.e.div ux).via (by unfold Chart.e;field_simp) (zero_div _)
  have j : Near v (w.D₁/(w.δ*w.δ)) (-64/w.x) := by
    refine ((f.e.div (b.norm 6)).sub (f.d.div ux)).via ?_ (by ring)
    linear_combination (norm := (field_simp;ring)) (1/(w.x*w.δ*w.δ))*r.r0
  have s := (((b.digit 2).mul f.f).mul f.g).div (b.norm 3)
  have q := ((f.d.sub ((b.digit 2).mul j)).sub h).sub s
  have gap : v ((w.D₀-2*w.D₁-w.H-2*w.F*w.G/3)/(w.δ*w.δ))<1 := by
    have u := (j.add h).le
    rw [←add_div,map_div₀] at u
    rw [map_div₀]
    exact (div_lt_div_of_pos_right g (v.pos_iff.mpr (mul_ne_zero nd nd))).trans_le u
  have y : Near v (64-2*(-64/w.x)-0-2*(-4)*(-4)/3) 0 :=
    q.symm.trans ((Near.small gap).via (by ring) rfl)
  have k : Near v (w.x+12/5) 0 :=
    (((y.mul (Near.refl ux.le)).mul (b.digit 3)).div (b.norm 160)).via
      (by field_simp;ring) (by ring)
  exact (k.sub ((b.digit 12).div (b.norm 5))).via (by ring) (by ring)

theorem impossible (r : Rows w) (b : Bounds v w) (g : Gap v w) : False := by
  rcases le_or_gt (v w.δ) (v w.h) with t|t
  · exact slow r b t
  have f := fast r b t
  have m := f.forced r b g
  have u : Near v 1 1 := Near.refl (map_one v).le
  have j := cubic_near (b.digit 40) (b.digit 60) (b.digit 40) (b.digit 8) m u
  have bad : Near v 0 1976 := by
    refine ((((f.finite r b).2.symm.trans j).mul (b.digit 125))).via (zero_mul _).symm ?_
    unfold cubic
    norm_num
  exact (bad.vanish rfl).ne (b.norm 1976)

#print axioms Fast.forced
#print axioms impossible
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
