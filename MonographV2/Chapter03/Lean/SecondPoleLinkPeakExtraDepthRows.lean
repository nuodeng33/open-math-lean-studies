import SecondPoleLinkPeakExtraWeight
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

/-- In the deep quartic chart h is the inverse quartic and δ is the
square of the quartic divided by the constant. All eleven equations
are expressed in units of a,b,ab. The first two columns of the low
rows are kept together when their exact values are immaterial. -/
structure Chart (K : Type) where
  x : K
  u : K
  h : K
  δ : K
  F : K
  G : K
  S : K
  Z : K
  H : K
  D₀ : K
  D₁ : K
  k4 : K
  k5 : K
  k6 : K
  k7 : K
  k8 : K
  k9 : K
  k10 : K
  y6 : K
  y7 : K
  c8 : K
  c9 : K
  c10 : K
  a0 : K
  a1 : K
  a2 : K
  a3 : K
  b0 : K
  b1 : K
  b2 : K
  b3 : K

def Chart.e (w : Chart K) := w.x*w.H
def Chart.J (w : Chart K) := w.D₁+3*(w.F+w.G)
def Chart.M (w : Chart K) := w.J-w.e/2

structure Rows (w : Chart K) : Prop where
  r0 : -w.e*w.x/6+w.D₁*w.x+w.D₀=0
  r1 : w.a0+w.x*(w.a1+w.x*(w.a2+w.x*w.a3))+w.F*w.u=0
  r3 : w.b0+w.x*(w.b1+w.x*(w.b2+w.x*w.b3))+w.M*w.u=0
  r4 : w.δ*(w.h^2*w.k4-w.h*w.D₀)-w.e/3=0
  r5 : w.δ*(w.h*w.k5-w.F)+2*w.S=0
  r6 : w.δ*(w.h*w.k6-w.G)+2*w.Z+w.y6*w.e=0
  r7 : w.δ*(w.h*w.k7-w.D₁-6*(w.F+w.G)+w.e/2)-w.D₀-4*(w.S+w.Z)+w.y7*w.e=0
  r8 : w.δ*w.k8+w.h*w.c8-2*w.F=0
  r9 : w.δ*w.k9+w.h*w.c9-2*w.G=0
  r10 : w.δ*w.k10+w.h*w.c10-2*w.J+2*w.e/3=0

structure Bounds (v : Valuation K Γ) (w : Chart K) : Prop where
  num : ∀ n : ℕ, n≠0 → v (n:K)=1
  h : v w.h<1
  δ : v w.δ<1
  hn : w.h≠0
  δn : w.δ≠0
  H : v w.H<1
  d : v w.D₀<1
  k4 : v w.k4≤1
  k5 : v w.k5≤1
  k6 : v w.k6≤1
  k7 : v w.k7≤1
  y6 : v w.y6≤1
  y7 : v w.y7≤1
  k8 : v (w.k8-(-8))<1
  k9 : v (w.k9-(-8))<1
  k10 : v (w.k10-(-48))<1
  c8 : v (w.c8-40)<1
  c9 : v (w.c9-40)<1
  c10 : v (w.c10-(-400))<1
  a0 : v (w.a0-(-40))<1
  a1 : v (w.a1-(-60))<1
  a2 : v (w.a2-(-40))<1
  a3 : v (w.a3-(-8))<1
  b0 : v (w.b0-400)<1
  b1 : v (w.b1-600)<1
  b2 : v (w.b2-400)<1
  b3 : v (w.b3-80)<1
  lift8 : v (w.c8+w.a0)≤max (v w.S) (max (v w.Z) (v w.e))
  lift10 : v (w.c10+w.b0)≤max (v w.S) (max (v w.Z) (v w.e))

def Gap (v : Valuation K Γ) (w : Chart K) : Prop :=
  v (w.D₀-2*w.D₁-w.H-2*w.F*w.G/3)<v (w.D₁+w.H)

#print axioms Chart
#print axioms Chart.e
#print axioms Chart.J
#print axioms Chart.M
#print axioms Rows
#print axioms Bounds
#print axioms Gap
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

structure Near (v : Valuation K Γ) (x y : K) : Prop where
  le : v x≤1
  diff : v (x-y)<1

namespace Near
variable {x y z t a b : K}

theorem refl (h : v x≤1) : Near v x x :=
  ⟨h,by rw [sub_self,map_zero];exact zero_lt_one⟩

theorem small (h : v x<1) : Near v x 0 :=
  ⟨h.le,by rwa [sub_zero]⟩

theorem of_gap (h : v y≤1) (e : v (x-y)<1) : Near v x y :=
  ⟨by have j := v.map_add_le e.le h;rwa [sub_add_cancel] at j,e⟩

theorem via (h : Near v x y) (e : a=x) (f : y=b) : Near v a b := by
  rwa [e,←f]

theorem right (h : Near v x y) : v y≤1 := by
  have m := v.map_sub_le h.le h.diff.le
  rwa [sub_sub_cancel] at m

theorem symm (h : Near v x y) : Near v y x :=
  ⟨h.right,by rw [←neg_sub,v.map_neg];exact h.diff⟩

theorem trans (h : Near v x y) (k : Near v y z) : Near v x z :=
  ⟨h.le,by have j := v.map_add_lt h.diff k.diff;rwa [sub_add_sub_cancel] at j⟩

theorem neg (h : Near v x y) : Near v (-x) (-y) :=
  ⟨by rw [v.map_neg];exact h.le,by rw [neg_sub_neg];exact h.symm.diff⟩

theorem add (h : Near v x y) (k : Near v z t) : Near v (x+z) (y+t) :=
  ⟨v.map_add_le h.le k.le,by
    rw [show x+z-(y+t)=(x-y)+(z-t) by ring]
    exact v.map_add_lt h.diff k.diff⟩

theorem sub (h : Near v x y) (k : Near v z t) : Near v (x-z) (y-t) :=
  (h.add k.neg).via (sub_eq_add_neg _ _) (sub_eq_add_neg _ _).symm

theorem mul (h : Near v x y) (k : Near v z t) : Near v (x*z) (y*t) := by
  refine ⟨by rw [map_mul];exact (mul_le_of_le_one_left zero_le h.le).trans k.le,?_⟩
  rw [show x*z-y*t=x*(z-t)+(x-y)*t by ring]
  apply v.map_add_lt
  · rw [map_mul];exact (mul_le_of_le_one_left zero_le h.le).trans_lt k.diff
  rw [map_mul];exact (mul_le_of_le_one_right zero_le k.right).trans_lt h.diff

theorem div (h : Near v x y) (k : v z=1) : Near v (x/z) (y/z) :=
  ⟨by rw [map_div₀,k,div_one];exact h.le,
    by rw [←sub_div,map_div₀,k,div_one];exact h.diff⟩

theorem unit (h : Near v x y) (k : v y=1) : v x=1 := by
  apply h.le.antisymm
  by_contra! z
  have j := v.map_sub_lt z h.diff
  rw [sub_sub_cancel,k] at j
  exact lt_irrefl _ j

theorem tiny (h : Near v x 0) : v x<1 := by simpa only [sub_zero] using h.diff

theorem vanish (h : Near v x y) (k : x=0) : v y<1 := by
  rw [k] at h
  exact h.symm.tiny

theorem away (h : Near v x y) (k : v y=1) : x≠0 := v.pos_iff.mp (by rw [h.unit k];exact zero_lt_one)

theorem quotient (h : Near v x y) (k : Near v z t) (u : v t=1) : Near v (x/z) (y/t) := by
  have a := h.mul k.symm
  have t0 := v.pos_iff.mp (by rw [u];exact zero_lt_one)
  have z0 := k.away u
  have j : Near v (x*t) (y*z) := a
  exact (j.div (show v (z*t)=1 by rw [map_mul,k.unit u,u,one_mul])).via
    (by field_simp) (by field_simp)

end Near

variable {w : Chart K}

theorem Bounds.norm (b : Bounds v w) (n : ℕ) [n.AtLeastTwo] : v (OfNat.ofNat n : K)=1 := by
  have h : n≠0 := by have z := Nat.AtLeastTwo.one_lt (n:=n);omega
  exact b.num n h

theorem Bounds.digit (b : Bounds v w) (n : ℕ) [n.AtLeastTwo] :
    Near v (OfNat.ofNat n : K) (OfNat.ofNat n) := Near.refl (b.norm n).le

#print axioms Near
#print axioms Near.refl
#print axioms Near.small
#print axioms Near.of_gap
#print axioms Near.via
#print axioms Near.right
#print axioms Near.symm
#print axioms Near.trans
#print axioms Near.neg
#print axioms Near.add
#print axioms Near.sub
#print axioms Near.mul
#print axioms Near.div
#print axioms Near.unit
#print axioms Near.tiny
#print axioms Near.vanish
#print axioms Near.away
#print axioms Near.quotient
#print axioms Bounds.norm
#print axioms Bounds.digit
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
