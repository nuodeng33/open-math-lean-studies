module

public import SignBudget.UpperProfile

@[expose] public section

/-!
# Rational interval certificate for the second four-product equation

The rectangle is deliberately wider than the algebraic root isolators.
A sign change in K between 1 and 4 suffices.
-/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6500

open Set Filter Topology Polynomial
noncomputable section
namespace SignBudget.Four

private structure Box (x l u : ℝ) : Prop where
  lo : l ≤ x
  hi : x ≤ u

namespace Box

variable {x y a b c d l u : ℝ}
private theorem exactVal (x : ℝ) : Box x x x := ⟨le_rfl,le_rfl⟩
private theorem relax (h : Box x a b) (hl : l ≤ a) (hu : b ≤ u) : Box x l u :=
  ⟨hl.trans h.lo,h.hi.trans hu⟩
private theorem add (h : Box x a b) (g : Box y c d) : Box (x+y) (a+c) (b+d) :=
  ⟨add_le_add h.lo g.lo,add_le_add h.hi g.hi⟩
private theorem sub (h : Box x a b) (g : Box y c d) : Box (x-y) (a-d) (b-c) :=
  ⟨sub_le_sub h.lo g.hi,sub_le_sub h.hi g.lo⟩
private theorem neg (h : Box x a b) : Box (-x) (-b) (-a) :=
  ⟨neg_le_neg h.hi,neg_le_neg h.lo⟩
private theorem half (h : Box x a b) : Box (x/2) (a/2) (b/2) :=
  ⟨by linarith [h.lo],by linarith [h.hi]⟩
private theorem twice (h : Box x a b) : Box (2*x) (2*a) (2*b) :=
  ⟨by linarith [h.lo],by linarith [h.hi]⟩

private theorem linear (h : Box x a b) (ha : Box (a*y) l u)
    (hb : Box (b*y) l u) : Box (x*y) l u := by
  rcases le_total 0 y with hp|hn
  · exact ⟨ha.lo.trans (mul_le_mul_of_nonneg_right h.lo hp),
      (mul_le_mul_of_nonneg_right h.hi hp).trans hb.hi⟩
  · exact ⟨hb.lo.trans (mul_le_mul_of_nonpos_right h.hi hn),
      (mul_le_mul_of_nonpos_right h.lo hn).trans ha.hi⟩

private theorem mul (h : Box x a b) (g : Box y c d) :
    Box (x*y) (min (min (a*c) (a*d)) (min (b*c) (b*d)))
      (max (max (a*c) (a*d)) (max (b*c) (b*d))) := by
  apply h.linear
  · rw [mul_comm a y]
    apply g.linear <;> constructor <;> rw [mul_comm _ a] <;> simp
  · rw [mul_comm b y]
    apply g.linear <;> constructor <;> rw [mul_comm _ b] <;> simp

private theorem square (h : Box x a b) :
    Box (x^2) (min (min (a*a) (a*b)) (min (b*a) (b*b)))
      (max (max (a*a) (a*b)) (max (b*a) (b*b))) := by rw [sq];exact h.mul h

end Box

private structure InShape (v : ℕ → ℝ) : Prop where
  v15 : Box (v 15) (-2.51638004) (-2.51637789)
  v14 : Box (v 14) (-8) (-8)
  v13 : Box (v 13) 22.19535130 22.19537020
  v12 : Box (v 12) 28 28
  v11 : Box (v 11) (-85.32537855) (-85.32530596)
  v10 : Box (v 10) (-56) (-56)
  v9  : Box (v 9) 187.32185742 187.32201679
  v8  : Box (v 8) 70 70
  v6  : Box (v 6) (-56) (-56)
  v5  : Box (v 5) 231.49147183 231.49166877
  v4  : Box (v 4) 28 28
  v3  : Box (v 3) (-136.71311894) (-136.71300263)

private theorem inShape {a b : ℝ} (ha : a ∈ Icc (0.2350996:ℝ) 0.2350998)
    (hb : b ∈ Icc (0.408400060469:ℝ) 0.408400060470) :
    InShape (normalizeAt a (C a*Z + remainder7 b 0)) := by
  have hp : 0 < a := by linarith [ha.1]
  have he : ((X:Poly)^2-1)^7 = X^14-C 7*X^12+C 21*X^10-C 35*X^8+
      C 35*X^6-C 21*X^4+C 7*X^2-1 := by
    norm_num [map_ofNat]
    ring
  unfold normalizeAt remainder7
  rw [he]
  constructor
  all_goals
    simp only [map_zero,add_zero,←mul_assoc]
    norm_num [Z,hermite,coeff_add,coeff_sub,coeff_C_mul,coeff_mul_X,coeff_mul_C,
      coeff_X_pow,coeff_one,coeff_X]
    constructor
    · rw [le_div_iff₀ hp]
      linarith only [ha.1,ha.2,hb.1,hb.2]
    · rw [div_le_iff₀ hp]
      linarith only [ha.1,ha.2,hb.1,hb.2]

private structure OcticRanges (v : ℕ → ℝ) : Prop where
  r7 : Box (m7 v) (-1.25819003) (-1.25818893)
  r6 : Box (m6 v) (-4.79152108) (-4.79151969)
  r5 : Box (m5 v) 5.06903159 5.06904807
  r4 : Box (m4 v) 8.89846230 8.89849528
  r3 : Box (m3 v) (-7.17837785) (-7.17820424)
  r2 : Box (m2 v) (-7.24223029) (-7.24175002)
  r1 : Box (m1 v) 5.04657765 5.04842524
  r0 : Box (m0 v) 3.44318396 3.44911723

private theorem octic_ranges {v : ℕ → ℝ} (s : InShape v) : OcticRanges v := by
  have r7 : Box (m7 v) (-1.25819003) (-1.25818893) := by
    apply s.v15.half.relax <;> norm_num
  have r6 : Box (m6 v) (-4.79152108) (-4.79151969) := by
    apply (s.v14.sub r7.square).half.relax <;> norm_num
  have r5 : Box (m5 v) 5.06903159 5.06904807 := by
    apply (s.v13.sub (r7.twice.mul r6)).half.relax <;> norm_num
  have r4 : Box (m4 v) 8.89846230 8.89849528 := by
    apply ((s.v12.sub (r7.twice.mul r5)).sub r6.square).half.relax <;> norm_num
  have r3 : Box (m3 v) (-7.17837785) (-7.17820424) := by
    apply ((s.v11.sub (r7.twice.mul r4)).sub (r6.twice.mul r5)).half.relax <;> norm_num
  have r2 : Box (m2 v) (-7.24223029) (-7.24175002) := by
    apply (((s.v10.sub (r7.twice.mul r3)).sub (r6.twice.mul r4)).sub r5.square).half.relax <;>
      norm_num
  have r1 : Box (m1 v) 5.04657765 5.04842524 := by
    apply (((s.v9.sub (r7.twice.mul r2)).sub (r6.twice.mul r3)).sub
      (r5.twice.mul r4)).half.relax <;> norm_num
  have r0 : Box (m0 v) 3.44318396 3.44911723 := by
    apply ((((s.v8.sub (r7.twice.mul r1)).sub (r6.twice.mul r2)).sub
      (r5.twice.mul r3)).sub r4.square).half.relax <;> norm_num
  exact ⟨r7,r6,r5,r4,r3,r2,r1,r0⟩

private theorem lower_k {v : ℕ → ℝ} (s : InShape v) (r : OcticRanges v) :
    bottomEquation v 1 < 0 := by
  have k := Box.exactVal 1
  have R := r.r0.add k.half
  have e6 : Box (error6 v 1) 7.95 8.05 := by
    apply (((s.v6.sub (r.r6.twice.mul R)).sub (r.r5.twice.mul r.r1)).sub
      (r.r4.twice.mul r.r2)).sub r.r3.square |>.relax <;> norm_num
  have e5 : Box (error5 v 1) (-2.37) (-2.26) := by
    apply (((s.v5.sub (r.r5.twice.mul R)).sub (r.r4.twice.mul r.r1)).sub
      (r.r3.twice.mul r.r2)).relax <;> norm_num
  have e4 : Box (error4 v 1) (-22.29) (-22.14) := by
    apply (((s.v4.sub (r.r4.twice.mul R)).sub (r.r3.twice.mul r.r1)).sub
      r.r2.square).relax <;> norm_num
  have e3 : Box (error3 v 1) (-7.02) (-6.89) := by
    apply ((s.v3.sub (r.r3.twice.mul R)).sub (r.r2.twice.mul r.r1)).relax <;> norm_num
  have a := r.r7.half
  have u : Box (adjust2 v 1) (-8.45) (-8.34) := by
    apply (e6.neg.sub (a.square.mul k)).relax <;> norm_num
  have w : Box (adjust1 v 1) (-3.07) (-2.87) := by
    apply (e5.neg.sub (a.mul u)).relax <;> norm_num
  have q : Box (m7 v/2*(error4 v 1+m7 v/2*adjust1 v 1)-error3 v 1) 19 21 := by
    apply ((a.mul (e4.add (a.mul w))).sub e3).relax <;> norm_num
  have z := ((((Box.exactVal 4).mul k).mul q).add (a.mul u.square)).sub (u.twice.mul w)
  exact lt_of_le_of_lt z.hi (by norm_num)

private theorem upper_k {v : ℕ → ℝ} (s : InShape v) (r : OcticRanges v) :
    0 < bottomEquation v 4 := by
  have k := Box.exactVal 4
  have R := r.r0.add k.half
  have e6 : Box (error6 v 4) 22.33 22.42 := by
    apply (((s.v6.sub (r.r6.twice.mul R)).sub (r.r5.twice.mul r.r1)).sub
      (r.r4.twice.mul r.r2)).sub r.r3.square |>.relax <;> norm_num
  have e5 : Box (error5 v 4) (-17.58) (-17.47) := by
    apply (((s.v5.sub (r.r5.twice.mul R)).sub (r.r4.twice.mul r.r1)).sub
      (r.r3.twice.mul r.r2)).relax <;> norm_num
  have e4 : Box (error4 v 4) (-48.98) (-48.83) := by
    apply (((s.v4.sub (r.r4.twice.mul R)).sub (r.r3.twice.mul r.r1)).sub
      r.r2.square).relax <;> norm_num
  have e3 : Box (error3 v 4) 14.52 14.65 := by
    apply ((s.v3.sub (r.r3.twice.mul R)).sub (r.r2.twice.mul r.r1)).relax <;> norm_num
  have a := r.r7.half
  have u : Box (adjust2 v 4) (-24.01) (-23.91) := by
    apply (e6.neg.sub (a.square.mul k)).relax <;> norm_num
  have w : Box (adjust1 v 4) 2.36 2.55 := by
    apply (e5.neg.sub (a.mul u)).relax <;> norm_num
  have q : Box (m7 v/2*(error4 v 4+m7 v/2*adjust1 v 4)-error3 v 4) 16.9 17.4 := by
    apply ((a.mul (e4.add (a.mul w))).sub e3).relax <;> norm_num
  have z := ((((Box.exactVal 4).mul k).mul q).add (a.mul u.square)).sub (u.twice.mul w)
  exact lt_of_lt_of_le (by norm_num) z.lo

theorem rectangle_signs {a b : ℝ} (ha : a ∈ Icc (0.2350996:ℝ) 0.2350998)
    (hb : b ∈ Icc (0.408400060469:ℝ) 0.408400060470) :
    bottomEquation (normalizeAt a (C a*Z + remainder7 b 0)) 1 < 0 ∧
    0 < bottomEquation (normalizeAt a (C a*Z + remainder7 b 0)) 4 := by
  have s := inShape ha hb
  have r := octic_ranges s
  exact ⟨lower_k s r,upper_k s r⟩

/-- A crossing in the rectangle suffices for the leading upper estimate. -/
theorem seven_upper {a b : ℝ} (ha : a ∈ Icc (0.2350996:ℝ) 0.2350998)
    (hb : b ∈ Icc (0.408400060469:ℝ) 0.408400060470)
    (hnear : ∀ᶠ t in 𝓝 b, t ≠ b → 0 < (t-b)*obstructionAt (C a*Z + remainder7 t 0))
    {u : ℝ} (hu : 429*b/131072 < u) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, E 4 (1-h)/h^7 ≤ u := by
  obtain ⟨h₁,h₂⟩ := rectangle_signs ha hb
  exact upper_given_signs (by linarith [ha.1]) (by linarith [hb.1]) hnear h₁ h₂ hu

end SignBudget.Four
