import FirstPoleWideProduct
import FirstPoleWideAlgebraic
import FirstPoleWideMixedB

/-! The constant ratio controls both original shifts and every row of the parity-graded remainder, including the seventh. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}

variable {T V W L P O : K[X]} {t c s r : K}


variable {z : K}

theorem Top.center_product (rows : Top T V W L P O t c s r)
    (a : Integral v u T V W L P O)
    (hz : v z≤1) (e : z*t=1) (hs : v (z*s)≤1) (hr : v r≤u)
    (two : v 2=1) : v (z*c*P.coeff 11)≤u := by
  let p := P.coeff 11
  have hp : v p≤u := (a.p 11).2 (by decide)
  have f : z*c*P.coeff 11=z*O.coeff 11-(P.coeff 7-p*V.coeff 4)+
      z*s*(W.coeff 2*p)+2*(z*s)*r := by
    unfold p
    obtain ⟨q,_,_⟩ := rows
    linear_combination z*q-(P.coeff 7-P.coeff 11*V.coeff 4)*e
  have sm {x y : K} (h : v x≤1) (k : v y≤u) : v (x*y)≤u := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le h).trans k
  rw [f,mul_comm p (V.coeff 4)]
  exact v.map_add_le (v.map_add_le (v.map_sub_le (sm hz ((a.o 11).2 (by decide)))
    (v.map_sub_le ((a.p 7).2 (by decide)) (sm (a.v0 4).1 hp)))
    (sm hs (sm (a.w 2).1 hp))) (sm (Six.times_bounded v two.le hs) hr)

theorem Top.ratio_products (rows : Top T V W L P O t c s r)
    (a : Integral v u T V W L P O)
    (hu : u≤1) (hz : v z≤1) (e : z*t=1) (hs : v (z*s)≤1) (hr : v (z*r)≤u)
    (two : v 2=1) (hq : 1≤v (z^2*c)) :
    let q := z^2*c
    v (q*s)≤1 ∧ v (q*r)≤u ∧ v s≤1 ∧ v r≤u ∧ v (z*c*P.coeff 11)≤u ∧
      v (q*P.coeff 11)≤v z*u := by
  intro q
  obtain ⟨_,m,n⟩ := (rows.scaled z).products (a.scaled hz) (by rw [e,map_one]) hs hr hu two
  rw [show z*c*(z*s)=q*s by unfold q;ring] at m
  rw [show z*c*(z*r)=q*r by unfold q;ring] at n
  have lower (x : K) : v x≤v (q*x) := by
    rw [map_mul]
    exact le_mul_of_one_le_left zero_le hq
  have p := rows.center_product a hz e hs ((lower r).trans n) two
  refine ⟨m,n,(lower s).trans m,(lower r).trans n,p,?_⟩
  rw [show q*P.coeff 11=z*(z*c*P.coeff 11) by unfold q;ring,map_mul]
  exact mul_le_mul_of_nonneg_left p zero_le

#print axioms Top.center_product
#print axioms Top.ratio_products
end

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}

variable {T V W L P O : K[X]} {t c s r : K}


theorem Integral.variation_good (a : Integral v u T V W L P O) {z b d p : K}
    (hu : u≤1) (hz : v z≤1) (hs : v s≤1) (hr : v r≤u)
    (hb : v b≤1) (hd : v d≤u) (hp : v p≤u) :
    (parityGrade v u).Good (variation T V W L P O z s r b d p) := by
  let g := parityGrade v u
  have ev {x : K} (k : v x≤1) : g.pure 0 x := ⟨k,fun h => False.elim (by omega)⟩
  have shape {x y : K} (h : v x≤1) (k : v y≤u) : g.Good (Peak.Wide.B x y) := by
    have x2 : g.pure 2 x := ⟨h,fun t => False.elim (by omega)⟩
    have y1 : g.pure 1 y := ⟨k.trans hu,fun _ => k⟩
    exact g.good_add (g.mono x2) (by simpa only [pow_one] using g.mono y1)
  have e2 : g.pure 0 2 := by
    rw [show (2:K)=1+1 by ring]
    exact g.add g.one g.one
  have e3 : g.pure 0 3 := by
    rw [show (3:K)=2+1 by ring]
    exact g.add e2 g.one
  have t2 : g.Good 2 := by simpa only [map_ofNat] using g.constant e2
  have t3 : g.Good 3 := by simpa only [map_ofNat] using g.constant e3
  have h1 : v (1:K)≤1 := (map_one _).le
  have zs := Six.times_bounded v hz hs
  have zr : v (z*r)≤u := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hz).trans hr
  have b0 := shape hs hr
  have q := g.good_add (g.good_mul (g.constant g.one) a.w) (shape zs zr)
  have low := (a.wide hu hz h1 zs zr).1
  have sq : g.pure 0 (z*s^2) := by
    rw [pow_two]
    exact g.mul (ev hz) (g.mul (ev hs) (ev hs))
  have e : g.pure 3 p := ⟨hp.trans hu,fun _ => hp⟩
  exact g.good_add (g.good_sub (g.good_sub (g.good_add (g.good_add
    (g.good_mul t3 (g.good_mul a.w b0))
    (g.good_mul (g.constant (g.mul e2 (ev hz))) (g.good_mul b0 b0)))
    (g.good_mul (g.constant sq) q)) low)
    (g.good_mul (g.good_mul t2 (shape hb hd)) a.v0)) (g.mono e)

#print axioms Integral.variation_good
end

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}

variable {T V W L P O : K[X]} {t c s r : K}


theorem Integral.remaining_bound (a : Integral v u T V W L P O) {z x y : K}
    (hu : u≤1) (hz : v z≤1) (hx : v x≤1) (hy : v y≤u) :
    v (rem7 T V W P O z x y)≤u := by
  have h1 : v (1:K)≤1 := (map_one _).le
  have h0 : v (0:K)≤1 := by rw [map_zero];exact zero_le
  have sm {x y : K} (a : v x≤1) (b : v y≤u) : v (x*y)≤u := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le a).trans b
  have a0 := ((a.wide hu h0 h1 hx hy).1 7).2 (by decide)
  have a1 := ((a.wide hu h1 h1 hx hy).1 7).2 (by decide)
  have e : e7 T V W P O z x y =
      (Peak.Wide.lower T V W L P O 1 1 x y).coeff 7-
      (Peak.Wide.lower T V W L P O 0 1 x y).coeff 7+(z-1)*O.coeff 7 := by
    simp only [e7,Peak.Wide.lower,coeff_sub,coeff_add,coeff_C_mul]
    ring
  have low : v (e7 T V W P O z x y)≤u := by
    rw [e]
    exact v.map_add_le (v.map_sub_le a1 a0)
      (sm (v.map_sub_le hz h1) ((a.o 7).2 (by decide)))
  obtain ⟨m,n,p⟩ := a.upper_errors hu hz hx hy
  have y0 : v (V.coeff 5*e10 T V W P O z x y)≤u := by
    rw [mul_comm]
    exact sm n ((a.v0 5).2 (by decide))
  have y1 : v (V.coeff 6^2)≤1 := by
    rw [map_pow]
    exact pow_le_one₀ zero_le (a.v0 6).1
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le low y0) (sm (a.v0 6).1 p))
    (sm (v.map_sub_le (a.v0 4).1 y1) m)

#print axioms Integral.remaining_bound
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
