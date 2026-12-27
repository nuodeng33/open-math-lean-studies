import SecondPoleLinkPeakExtraDepthRate

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}
variable {w : Chart K} {z : K}

def tail (x a b c : K) := a+x*(b+x*c)

def low8 (w : Chart K) :=
  w.k8+w.h^2*((w.c8+w.a0)/(w.δ*w.h))+
    w.h*(w.x/w.δ)*tail w.x w.a1 w.a2 w.a3

def low10 (w : Chart K) :=
  w.k10+w.h^2*((w.c10+w.b0)/(w.δ*w.h))+
    w.h*(w.x/w.δ)*tail w.x w.b1 w.b2 w.b3-w.h*(w.e/(w.δ*w.h))/3

variable [CharZero K]

theorem cancel_slow (r : Rows w) (nd : w.δ≠0) (nh : w.h≠0) :
    low8 w*(w.M/w.h)-low10 w*(w.F/w.h)=0 := by
  have a : low8 w+w.F/w.δ*(w.h*w.u-2)=0 := by
    unfold low8 tail
    linear_combination (norm := (field_simp;ring)) (1/w.δ)*(r.r8+w.h*r.r1)
  have b : low10 w+w.M/w.δ*(w.h*w.u-2)=0 := by
    have m := r.r3
    unfold Chart.M at m
    unfold low10 tail Chart.M
    linear_combination (norm := (field_simp;ring)) (1/w.δ)*(r.r10+w.h*m)
  linear_combination (norm := (field_simp;ring)) (w.M/w.h)*a-(w.F/w.h)*b

theorem slow (r : Rows w) (b : Bounds v w) (le : v w.δ≤v w.h) : False := by
  have nh := b.hn
  have nd := b.δn
  have t : Rate v w w.h := ⟨nh,by rw [div_self nh,map_one],
    by rw [map_div₀,div_le_one₀ (v.pos_iff.mpr nh)];exact le⟩
  have l := leading r b t
  have j := next_order r b t l (Near.refl t.a) l.f l.g l.first
  have u := (l.first.sub (l.eta.div (b.norm 6))).unit
    (by rw [div_self nh,mul_one,zero_div,sub_zero,v.map_neg];exact b.norm 320)
  have xu : v (w.x/w.δ)≤1 := by
    have k : w.x/w.δ*(w.D₁/w.h-w.e/w.h/6)= -(w.D₀/(w.δ*w.h)) := by
      linear_combination (norm := (field_simp;ring)) (1/(w.δ*w.h))*r.r0
    have p := congrArg v k
    rw [map_mul,u,mul_one,v.map_neg] at p
    exact p.le.trans j.d.le
  have va : v w.x≤1 := by
    rw [map_div₀,div_le_one₀ (v.pos_iff.mpr nd)] at xu
    exact xu.trans b.δ.le
  have x := Near.refl va
  have y := (Near.small b.h).mul (Near.refl xu)
  have h2 : v (w.h^2)<1 := by
    rw [sq,map_mul]
    exact (mul_le_of_le_one_right zero_le b.h.le).trans_lt b.h
  have m8 : Near v (low8 w) (-8) := by
    have m := (Near.of_gap (b.digit 8).neg.le b.k8).add (boundary b t j l b.lift8 h2)
    have a := Near.of_gap (b.digit 60).neg.le b.a1
    have c := Near.of_gap (b.digit 40).neg.le b.a2
    have f := Near.of_gap (b.digit 8).neg.le b.a3
    exact (m.add (y.mul (a.add (x.mul (c.add (x.mul f)))))).via rfl (by ring)
  have m10 : Near v (low10 w) (-48) := by
    have m := (Near.of_gap (b.digit 48).neg.le b.k10).add (boundary b t j l b.lift10 h2)
    have a := Near.of_gap (b.norm 600).le b.b1
    have c := Near.of_gap (b.norm 400).le b.b2
    have f := Near.of_gap (b.norm 80).le b.b3
    have z := m.add (y.mul (a.add (x.mul (c.add (x.mul f)))))
    exact (z.sub (((Near.small b.h).mul l.e).div (b.norm 3))).via rfl (by ring)
  have bad : Near v 0 2560 := by
    refine ((m8.mul l.m).sub (m10.mul l.f)).via (cancel_slow r nd nh).symm ?_
    unfold lead mixed
    rw [div_self nh]
    ring
  exact (not_lt_of_ge (b.norm 2560).ge) (bad.vanish rfl)

#print axioms tail
#print axioms low8
#print axioms low10
#print axioms cancel_slow
#print axioms slow
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
