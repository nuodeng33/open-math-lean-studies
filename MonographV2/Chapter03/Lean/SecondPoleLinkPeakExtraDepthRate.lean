import SecondPoleLinkPeakExtraDepthRows

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}
variable {w : Chart K} {z : K}

structure Rate (v : Valuation K Γ) (w : Chart K) (z : K) : Prop where
  nz : z≠0
  a : v (w.h/z)≤1
  b : v (w.δ/z)≤1

def lead (w : Chart K) (z : K) := 20*(w.h/z)-4*(w.δ/z)

def mixed (w : Chart K) (z : K) := -200*(w.h/z)-24*(w.δ/z)

structure Leading (v : Valuation K Γ) (w : Chart K) (z : K) : Prop where
  e : Near v (w.e/(w.δ*z)) 0
  eta : Near v (w.e/z) 0
  f : Near v (w.F/z) (lead w z)
  g : Near v (w.G/z) (lead w z)
  j : Near v (w.J/z) (mixed w z)
  m : Near v (w.M/z) (mixed w z)
  first : Near v (w.D₁/z) (-320*(w.h/z))

variable [CharZero K]

theorem leading (r : Rows w) (b : Bounds v w) (t : Rate v w z) : Leading v w z := by
  have nz := t.nz
  have nd := b.δn
  have h := Near.refl t.a
  have d := Near.refl t.b
  have e : Near v (w.e/(w.δ*z)) 0 := by
    have u := ((Near.small b.h).mul (Near.refl b.k4)).sub (Near.small b.d)
    refine ((b.digit 3).mul (h.mul u)).via ?_ (by ring)
    linear_combination (norm := (field_simp;ring)) (-3/(w.δ*z))*r.r4
  have f0 : Near v (w.e/z) 0 :=
    (e.mul (Near.refl b.δ.le)).via (by field_simp) (zero_mul _)
  have f : Near v (w.F/z) (lead w z) := by
    have j := d.mul (Near.of_gap (b.digit 8).neg.le b.k8)
    have i := h.mul (Near.of_gap (b.norm 40).le b.c8)
    refine ((j.add i).div (b.norm 2)).via ?_ (by unfold lead;ring)
    linear_combination (norm := (field_simp;ring)) (-1/(2*z))*r.r8
  have g : Near v (w.G/z) (lead w z) := by
    have j := d.mul (Near.of_gap (b.digit 8).neg.le b.k9)
    have i := h.mul (Near.of_gap (b.norm 40).le b.c9)
    refine ((j.add i).div (b.norm 2)).via ?_ (by unfold lead;ring)
    linear_combination (norm := (field_simp;ring)) (-1/(2*z))*r.r9
  have j : Near v (w.J/z) (mixed w z) := by
    have y := d.mul (Near.of_gap (b.digit 48).neg.le b.k10)
    have i := h.mul (Near.of_gap (b.digit 400).neg.le b.c10)
    refine (((y.add i).div (b.norm 2)).add (f0.div (b.norm 3))).via ?_ (by unfold mixed;ring)
    linear_combination (norm := (field_simp;ring)) (-1/(2*z))*r.r10
  refine ⟨e,f0,f,g,j,?_,?_⟩
  · exact (j.sub (f0.div (b.norm 2))).via (by unfold Chart.M;ring) (by ring)
  exact (j.sub ((b.digit 3).mul (f.add g))).via (by unfold Chart.J;ring)
    (by unfold mixed lead;ring)

#print axioms Rate
#print axioms lead
#print axioms mixed
#print axioms Leading
#print axioms leading
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}
variable {w : Chart K} {z : K}

structure SecondOrder (v : Valuation K Γ) (w : Chart K) (z s t d : K) : Prop where
  s : Near v (w.S/(w.δ*z)) s
  t : Near v (w.Z/(w.δ*z)) t
  d : Near v (w.D₀/(w.δ*z)) d

variable [CharZero K]

theorem next_order {p f g a : K} (r : Rows w) (b : Bounds v w)
    (t : Rate v w z) (l : Leading v w z)
    (ph : Near v (w.h/z) p) (hf : Near v (w.F/z) f)
    (hg : Near v (w.G/z) g) (ha : Near v (w.D₁/z) a) :
    let s := (f-p*w.k5)/2
    let u := (g-p*w.k6)/2
    SecondOrder v w z s u (p*w.k7-a-6*(f+g)-4*(s+u)) := by
  have nz := t.nz
  have nd := b.δn
  have s : Near v (w.S/(w.δ*z)) ((f-p*w.k5)/2) := by
    refine ((hf.sub (ph.mul (Near.refl b.k5))).div (b.norm 2)).via ?_ rfl
    linear_combination (norm := (field_simp;ring)) (1/(2*w.δ*z))*r.r5
  have u : Near v (w.Z/(w.δ*z)) ((g-p*w.k6)/2) := by
    have q := (Near.refl b.y6).mul l.e
    refine (((hg.sub (ph.mul (Near.refl b.k6))).sub q).div (b.norm 2)).via ?_ (by ring)
    linear_combination (norm := (field_simp;ring)) (1/(2*w.δ*z))*r.r6
  have j := (ph.mul (Near.refl b.k7)).sub ha
  have i := (j.sub ((b.digit 6).mul (hf.add hg))).add (l.eta.div (b.norm 2))
  have m := (i.sub ((b.digit 4).mul (s.add u))).add ((Near.refl b.y7).mul l.e)
  refine ⟨s,u,m.via ?_ (by ring)⟩
  linear_combination (norm := (field_simp;ring)) (-1/(w.δ*z))*r.r7

omit [CharZero K] in
theorem boundary {x y s t d : K} (b : Bounds v w)
    (t0 : Rate v w z) (k : SecondOrder v w z s t d) (l : Leading v w z)
    (e : v x≤max (v w.S) (max (v w.Z) (v w.e)))
    (hy : v y<1) : Near v (y*(x/(w.δ*z))) 0 := by
  have g : v (x/(w.δ*z))≤1 := by
    have u : v (w.δ*z)≠0 := (_root_.map_ne_zero v).mpr (mul_ne_zero b.δn t0.nz)
    have m := k.s.le
    have n := k.t.le
    have o := l.e.le
    rw [map_div₀,div_le_one₀ (pos_of_ne_zero u)] at m n o ⊢
    exact e.trans (max_le m (max_le n o))
  exact ((Near.small hy).mul (Near.refl g)).via rfl (zero_mul _)

#print axioms SecondOrder
#print axioms next_order
#print axioms boundary
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
