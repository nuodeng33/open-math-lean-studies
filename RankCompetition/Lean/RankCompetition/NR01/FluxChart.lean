module

public import RankCompetition.NR01.FluxTerms
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
Testing an integer polynomial on the disk by rectangular subdivisions.
The right endpoint of an interval is handled by closure at the last step.
-/

@[expose] public section
set_option autoImplicit false
open RankCompetition.TR05.Radix
namespace RankCompetition.NR01.Flux.Packed

structure Interval where
  lo : ℤ
  hi : ℤ
  den : ℕ

namespace Interval
def left (I : Interval) : Interval := ⟨2*I.lo,I.lo+I.hi,2*I.den⟩
def right (I : Interval) : Interval := ⟨I.lo+I.hi,2*I.hi,2*I.den⟩

def In (I : Interval) (z : ℝ) : Prop :=
  0 < I.den ∧ I.lo ≤ I.den*z ∧ I.den*z < I.hi

theorem split {I : Interval} {z : ℝ} (hz : I.In z) :
    I.left.In z ∨ I.right.In z := by
  obtain ⟨hd,hl,hr⟩ := hz
  simp only [In,left,right,Nat.cast_mul,Nat.cast_ofNat,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  have ht : 0 < 2*I.den := by omega
  by_cases h : (2:ℝ)*I.den*z < I.lo + (I.hi : ℝ)
  · exact Or.inl ⟨ht,by linarith,h⟩
  exact Or.inr ⟨ht,le_of_not_gt h,by linarith⟩

noncomputable def denAt (I : Interval) (t : ℝ) := (I.den:ℝ)*(1+t)
noncomputable def numAt (I : Interval) (t : ℝ) := (I.lo:ℝ)*1+(I.hi:ℝ)*t

theorem position {I : Interval} {z : ℝ} (hz : I.In z) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 < I.denAt t ∧ I.numAt t = I.denAt t * z := by
  obtain ⟨hd,hl,hr⟩ := hz
  have he := sub_pos.mpr hr
  let t := ((I.den:ℝ)*z-I.lo)/(I.hi-(I.den:ℝ)*z)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) he.le
  refine ⟨t,ht,by unfold denAt; positivity,?_⟩
  have ha : t*(I.hi-(I.den:ℝ)*z) = (I.den:ℝ)*z-I.lo :=
    div_mul_cancel₀ _ he.ne'
  unfold denAt numAt
  linarith

def N (I : Interval) (b : Box) := (Box.signed I.lo Box.unit).sum (Box.signed I.hi b)
def D (I : Interval) (b : Box) := Box.scalar I.den (Box.unit.sum b)

variable {B m : ℕ} {x y t : ℝ} {b : Box}

theorem N_eq (I : Interval) (h : Box.Represents B m x y b t) :
    Box.Represents B m x y (I.N b) (I.numAt t) :=
  (Box.Represents.const_one.int I.lo).add (h.int I.hi)

theorem D_eq (I : Interval) (h : Box.Represents B m x y b t) :
    Box.Represents B m x y (I.D b) (I.denAt t) :=
  (Box.Represents.const_one.add h).times I.den

end Interval

noncomputable def chart (z v : ℝ) := z * (1-v) * (2+v)

def transform (B m n : ℕ) (p : Terms) (I J : Interval) : Box :=
  let U := I.N (Box.X B)
  let A := I.D (Box.X B)
  let V := J.N (Box.Y B m)
  let C := J.D (Box.Y B m)
  homogenize n (((A.mul U).mul (C.sum V.flip)).mul ((Box.scalar 2 C).sum V))
    (A.mul V) (A.mul C) p

theorem positive {B m n K : ℕ} {p : Terms} {I J : Interval} {z v : ℝ}
    (hp : fit n p = true)
    (ht : (transform B m n p I J).ok B m K = true)
    (hi : I.In z) (hj : J.In v) : 0 ≤ evalP (chart z v) v p := by
  obtain ⟨x,hx,hA,he⟩ := Interval.position hi
  obtain ⟨y,hy,hC,hf⟩ := Interval.position hj
  have hu := I.N_eq (Box.Represents.var_X (B:=B) (m:=m) (x:=x) (y:=y))
  have ha := I.D_eq (Box.Represents.var_X (B:=B) (m:=m) (x:=x) (y:=y))
  have hv := J.N_eq (Box.Represents.var_Y (B:=B) (m:=m) (x:=x) (y:=y))
  have hc := J.D_eq (Box.Represents.var_Y (B:=B) (m:=m) (x:=x) (y:=y))
  rw [he] at hu
  rw [hf] at hv
  have hs := ((ha.prod hu).prod (hc.add hv.neg)).prod ((hc.times 2).add hv)
  have hl := ha.prod hv
  have eq : I.denAt x * (I.denAt x * z) * (J.denAt y + -(J.denAt y * v)) *
      (((2 : ℕ) : ℝ) * J.denAt y + J.denAt y * v) =
      (I.denAt x * J.denAt y)^2 * chart z v := by unfold chart; push_cast; ring
  rw [eq] at hs
  rw [←mul_assoc] at hl
  have h := (homogenizes hs hl (ha.prod hc) hp).nonneg hx hy ht
  exact nonneg_of_mul_nonneg_right h (pow_pos (mul_pos hA hC) n)

end RankCompetition.NR01.Flux.Packed
