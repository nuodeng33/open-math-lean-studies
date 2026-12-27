import FirstPoleWideProduct

/-! A dominant odd linear shift would be visible in the fifth projected coefficient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}

variable {T V W L P O : K[X]} {t c s r : K}

open Peak.Wide
theorem control_linear (rows : Top T V W L P O t c s r)
    (a : Integral v u T V W L P O) {z : K}
    (two : v 2=1) (three : v 3=1)
    (hv : Centered V 8) (hw : Centered W 4)
    (hz : v z<1) (e : z*t=1) (hs : v (z*s)≤1) (hr : v (z*r)≤1)
    (eq : cut V 5 (Peak.main T V W L P O t c s r)=0) :
    v (z*r)≤u := by
  by_contra! big
  let b := v (z*r)
  have pos : 0<b := zero_le.trans_lt big
  have ab := a.enlarge big.le
  have ht : v (z*t)≤1 := by rw [e,map_one]
  have hc : v (z*c)≤1 := by
    have H := ((rows.scaled z).products (ab.scaled hz.le) ht hs le_rfl hr two).2.2
    rw [map_mul] at H
    exact (mul_le_mul_iff_left₀ pos).mp (H.trans_eq (one_mul b).symm)
  have hq : v (z^2*c)<1 := by
    rw [pow_two,mul_assoc,map_mul]
    exact (mul_le_of_le_one_right zero_le hc).trans_lt hz
  obtain ⟨lo,sl⟩ := ab.wide hr hz.le (show v 1≤1 by rw [map_one]) hs le_rfl
  have low := (bounded_cut v b V _ 5 ab.v0 lo).2 (by decide)
  have up := (bounded_cut v b V _ 5 ab.v0 sl).2 (by decide)
  have small {x y : K} (hx : v x<1) (hy : v y≤b) : v (x*y)<b := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hy zero_le).trans_lt
      ((mul_lt_mul_of_pos_right hx pos).trans_eq (one_mul b))
  have m := scale_cut (T:=T) L P O z t c s r 5 (by decide) hv hw
  rw [eq,mul_zero,e,(cube_slots hv hw 1 (z*s) (z*r)).2.2.1,
    one_pow,one_mul,one_mul] at m
  have top : v (V.coeff 5-2*W.coeff 1)<b := by
    refine v.map_sub_lt (((a.v0 5).2 (by decide)).trans_lt big) ?_
    rw [map_mul,two,one_mul]
    exact ((a.w 1).2 (by decide)).trans_lt big
  have s1 := v.map_add_lt (v.map_add_lt (small hz low) (small hq up)) top
  have x : 3*(z*r)=z*cut V 5 (Peak.Wide.lower T V W L P O z 1 (z*s) (z*r))+
      z^2*c*cut V 5 (Peak.Wide.slope V L P z 1 (z*s) (z*r))+
        (V.coeff 5-2*W.coeff 1) := by
    linear_combination m
  rw [←x,map_mul,three,one_mul] at s1
  exact (lt_irrefl b) s1

#print axioms control_linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
