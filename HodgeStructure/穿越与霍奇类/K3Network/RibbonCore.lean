import RibbonEnds

namespace KSRibbon

variable {R : Type} [Ring R] {a b c : R}

def x (a c : R) := a*c+c*a

def y (a b c : R) := b*(a*c)+(1-b)*(c*a)

theorem b_first (h : Table a b c) : b*a = a - a*b := by
  exact eq_sub_of_add_eq' h.first

theorem b_last (h : Table a b c) : b*c = c - c*b := b_first (reverse h)

theorem b_ab (h : Table a b c) : b*(a*c) = a*c*b := by
  rw [← mul_assoc, b_first h, sub_mul, mul_assoc a b c, b_last h, mul_sub]
  noncomm_ring

theorem orth (h : Table a b c) : a*c*(c*a)=0 := by
  rw [mul_assoc a c, ← mul_assoc c c a, h.right,zero_mul,mul_zero]

theorem x_b (h : Table a b c) : x a c = b-b*b := by
  rw [x,eq_sub_iff_add_eq,add_assoc,add_comm (c*a),← add_assoc]
  exact h.middle

theorem comm_x_a (h : Table a b c) : x a c * a = a * x a c := by
  rw [x,add_mul,mul_add,mul_assoc c a a,h.left,← mul_assoc a a c,h.left]
  simp [mul_assoc]

theorem comm_x_b (h : Table a b c) : x a c * b = b * x a c := by
  rw [x_b h]
  noncomm_ring

theorem comm_x_c (h : Table a b c) : x a c * c = c * x a c := by
  simpa [x,add_comm] using comm_x_a (reverse h)

theorem comm_x_y (h : Table a b c) : Commute (x a c) (y a b c) := by
  have A : Commute (x a c) a := comm_x_a h
  have B : Commute (x a c) b := comm_x_b h
  have C : Commute (x a c) c := comm_x_c h
  exact (B.mul_right (A.mul_right C)).add_right
    (((Commute.one_right _).sub_right B).mul_right (C.mul_right A))

theorem scalar_square {i j b : R} (hz : i*j=0) (hz' : j*i=0)
    (bi : b*i=i*b) (bj : b*j=j*b) (hi : i+j=b-b*b) :
    (b*i+(1-b)*j)^2 = (i+j)*(b*i+(1-b)*j) - (i+j)^3 := by
  have C : (i+j)^3=(b-b*b)*(i*i+j*j) := by
    calc
      _ = (i+j)*((i+j)*(i+j)) := by noncomm_ring
      _ = (i+j)*(i*i+j*j) := by rw [add_mul i j (i+j),mul_add i i j,mul_add j i j,
          hz,hz',zero_add,add_zero]
      _ = _ := by rw [hi]
  have s (z : R) : i*(b*z)=b*(i*z) := by rw [← mul_assoc,← bi,mul_assoc]
  have t (z : R) : j*(b*z)=b*(j*z) := by rw [← mul_assoc,← bj,mul_assoc]
  rw [C]
  noncomm_ring [s,t,hz,hz']

theorem curve (h : Table a b c) : y a b c ^ 2 = x a c * y a b c - x a c ^ 3 :=
  scalar_square (orth h) (orth (reverse h)) (b_ab h) (b_ab (reverse h)) (x_b h)

theorem corner (h : Table a b c) :
    (a+b+c)*(a*c)*(a+b+c)=y a b c*(a+b+c) := by
  have A : (a+b+c)*(a*c)-y a b c = (c*a)*(b+c-1) := by
    have z : a*(a*c)=0 := by rw [← mul_assoc,h.left,zero_mul]
    rw [add_mul,add_mul,z,y,← mul_assoc c a c,sub_mul,one_mul,b_ab (reverse h)]
    noncomm_ring
  have B : (b+c-1)*(a+b+c)= -(a*(c+b)) := by
    calc
      _ = b*a + (a*c+b*b+c*a) + (b*c+c*b) + c*c - (a+b+c) - a*c := by noncomm_ring
      _ = _ := by rw [h.middle,h.last,h.right,b_first h]; noncomm_ring
  rw [← sub_eq_zero,← sub_mul,A,mul_assoc,B,mul_neg,← mul_assoc,
     mul_assoc c a a,h.left,mul_zero,zero_mul,neg_zero]

end KSRibbon