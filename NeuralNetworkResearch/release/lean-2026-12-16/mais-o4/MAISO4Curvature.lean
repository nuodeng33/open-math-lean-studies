import MAISO4Winner
/-! # A divided difference and exact scaled row expansions -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

def diffBB (q a g b u v w x y z : ℝ) :=
  let N := (a+1)*(b+g)^2
  let dn := x*(w+v)^2+(a+1)*(z+y)*(w+v+b+g)
  let dU := x*(u+a)*v+a^2*y;
  -q*(1-q)*(z*g-y*b)/(v*g) + q^2/2*(dn*(a^2*g)-dU*N)/((u^2*v)*(a^2*g))

theorem bb_identity (q a g b u v w x y z r : ℝ)
    (ha : 0 < a) (hg : g < 0) (hu : 0 < u) (hv : v < 0)
    (he : u = a+r*x) (hf : v = g+r*y) (hh : w = b+r*z) :
    bb q u v w = bb q a g b + r*diffBB q a g b u v w x y z := by
  have h₁ : w/v - b/g = r*((z*g-y*b)/(v*g)) := by
    field_simp [hv.ne,hg.ne]
    rw [hf,hh]
    ring
  have hd : u^2*v-a^2*g = r*(x*(u+a)*v+a^2*y) := by rw [he,hf]; ring
  have hn : (u+1)*(w+v)^2-(a+1)*(b+g)^2 =
      r*(x*(w+v)^2+(a+1)*(z+y)*(w+v+b+g)) := by rw [he,hf,hh];ring
  have h₂ : (u+1)*(w+v)^2/(u^2*v)-(a+1)*(b+g)^2/(a^2*g) =
      r*((x*(w+v)^2+(a+1)*(z+y)*(w+v+b+g))*(a^2*g)-
        (x*(u+a)*v+a^2*y)*((a+1)*(b+g)^2))/((u^2*v)*(a^2*g)) := by
    field_simp [hv.ne,hg.ne]
    linear_combination (a^2*g)*hn - ((a+1)*(b+g)^2)*hd
  unfold bb J diffBB
  linear_combination -q*(1-q)*h₁ + q^2/2*h₂

def ripple (q r x y z t : ℝ) :=
  let u := A q+r*x
  let v := -A q+r*y
  let w := B q+r*z
  diffBB q (A q) (-A q) (B q) u v w x y z*t^2*sigma q +
    cc q u v w*t^3*kappa q + r*dd q u v*t^4*kurt q

theorem ripple_zero (q t : ℝ) : ripple q 0 0 0 0 t = skew q * kappa q * t^3 := by
  simp [ripple,diffBB,skew]
  ring

theorem ripple_cont {q : ℝ} (ha : 0 < A q) (x y z t : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      ripple q p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) (0,x,y,z,t) := by
  simp only [ripple,diffBB,cc,dd,J]
  fun_prop (disch := simp [ha.ne'])

#print axioms bb_identity
#print axioms ripple_cont

end
end MAIS.O4.Endpoint
