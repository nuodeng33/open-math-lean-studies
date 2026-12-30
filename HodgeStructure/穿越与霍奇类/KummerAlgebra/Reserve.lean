import Std

/-!
Cleared-denominator identities from the two-row conservation formula,
the degree-four Schur bound and its weight-gap certificate.
-/
namespace Kummer.Reserve

theorem signal (s B E κ n : Rat) :
    4*n*κ^2*(B*s^2+E*s-κ^2*n)+(2*κ^2*n-E*s)^2 =
      (4*B*n*κ^2+E^2)*s^2 := by grind

theorem reserve (w A n x l : Rat) :
    (w+n+A+2*l*x)^2-4*l^2*(n+x^2) =
    4*(n+x^2)*(w+A-(x-l)^2) + (w+A-n+2*l*x-2*x^2)^2 := by grind

theorem anchor (w c n : Rat) :
    let s := w + n + c
    let g := (5*c-4)/2
    4*(s^2*(c-1)+c*(5*c-4)/4*s-(c/2)^2*n) =
      4*(w+1)*(4*n*(c-1)+g^2)+(c-1)*(2*w-2*n-3*c+4)^2 := by
  dsimp
  grind

theorem weightMoment (r g s : Rat) :
    (r*(r-1)+6)*s^2+2*r*g =
      r*(r-1)*s^2+2*r*s + 2*(r*g+3*s^2-r*s) := by grind

theorem fourthGap (r j k : Rat) :
    r*(2*j+k)-3*j*k-3*(r-1) =
      (3*(j-1)*(r-1-j)+(k-j)*(r-3*j)) := by grind

theorem fourthAlt (r j k : Rat) :
    r*(2*j+k)-3*j*k-3*(r-1) =
      3*(k-1)*(r-1-k)+(k-j)*(3*k-2*r) := by grind

theorem fourthPositive (r j k : Rat) (hr : 4 ≤ r) (hj : 1 ≤ j)
    (hjk : j ≤ k) (hk : k ≤ r-1) :
    0 ≤ r*(2*j+k)-3*j*k-3*(r-1) := by
  by_cases h : 0 ≤ 3*k-2*r
  · have h₁ := Rat.mul_nonneg (show 0 ≤ k-1 by grind) (show 0 ≤ r-1-k by grind)
    have h₂ := Rat.mul_nonneg (show 0 ≤ k-j by grind) h
    have he := fourthAlt r j k
    grind
  · have h₁ := Rat.mul_nonneg (show 0 ≤ k-1 by grind) (show 0 ≤ r-3 by grind)
    have h₂ := Rat.mul_nonneg (show 0 ≤ j-1 by grind) (show 0 ≤ 2*r-3*k by grind)
    grind

def second (r i j : Rat) :=
  (r^2-3*r+3)*j*(r-i)+(r-1)*(-(r-1)-r^2+3*r*i-2*i^2+r*j-2*j^2)

theorem secondDiag (r i : Rat) :
    second r i i = (r^2+r-1)*(i-1)*(r-1-i) := by
    unfold second
    grind

theorem secondEdge (r : Rat) :
    second r 1 (r-1) = (r-1)^2*(r-2)*(r-3) := by
    unfold second
    grind

theorem secondInterp (r i j : Rat) :
    (r-1-i)*second r i j =
      (r-1-j)*second r i i + (j-i)*second r i (r-1) +
        2*(r-1)*(r-1-i)*(j-i)*(r-1-j) := by
    unfold second
    grind

theorem secondEndInterp (r i : Rat) :
    (r-2)*second r i (r-1) =
      (r-1-i)*second r 1 (r-1) + (i-1)*second r (r-1) (r-1) +
        2*(r-1)*(r-2)*(i-1)*(r-1-i) := by
    unfold second
    grind

theorem secondDiagNN (r i : Rat) (hr : 4 ≤ r) (hi : 1 ≤ i) (h : i ≤ r-1) :
    0 ≤ second r i i := by
  rw [secondDiag]
  have hr₂ := Rat.pow_nonneg (n:=2) (show 0 ≤ r by grind)
  exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)

theorem secondEndNN (r i : Rat) (hr : 4 ≤ r) (hi : 1 ≤ i) (h : i ≤ r-1) :
    0 ≤ second r i (r-1) := by
  have h₁ : 0 ≤ second r 1 (r-1) := by
    rw [secondEdge]
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (by grind)) (by grind)) (by grind)
  have h₂ := secondDiagNN r (r-1) hr (by grind) (by grind)
  have p := Rat.mul_nonneg (show 0 ≤ r-1-i by grind) h₁
  have q := Rat.mul_nonneg (show 0 ≤ i-1 by grind) h₂
  have u := Rat.mul_nonneg (show 0 ≤ 2*(r-1) by grind) (show 0 ≤ r-2 by grind)
  have v := Rat.mul_nonneg (Rat.mul_nonneg u (show 0 ≤ i-1 by grind)) (show 0 ≤ r-1-i by grind)
  have z := secondEndInterp r i
  apply Rat.le_of_mul_le_mul_left (c:=r-2)
  · rw [z]
    have w := Rat.add_nonneg (Rat.add_nonneg p q) v
    grind
  · grind

theorem secondNN (r i j : Rat) (hr : 4 ≤ r) (hi : 1 ≤ i)
    (hij : i ≤ j) (hj : j ≤ r-1) : 0 ≤ second r i j := by
  have a := secondDiagNN r i hr hi (by grind)
  by_cases hz : i = r-1
  · have h : j=i := by grind
    exact h.symm ▸ a
  have b := secondEndNN r i hr hi (by grind)
  have p := Rat.mul_nonneg (show 0 ≤ r-1-j by grind) a
  have q := Rat.mul_nonneg (show 0 ≤ j-i by grind) b
  have x := Rat.mul_nonneg (show 0 ≤ 2*(r-1) by grind) (show 0 ≤ r-1-i by grind)
  have y := Rat.mul_nonneg (Rat.mul_nonneg x (show 0 ≤ j-i by grind)) (show 0 ≤ r-1-j by grind)
  apply Rat.le_of_mul_le_mul_left (c:=r-1-i)
  · rw [secondInterp]
    have w := Rat.add_nonneg (Rat.add_nonneg p q) y
    grind
  · grind

theorem firstNN (r i : Rat) (hi : 1 ≤ i) (h : i ≤ r-1) :
    0 ≤ i*(r-i)*(i-1)*(r-i-1) := by
  have hp := Rat.mul_nonneg (show 0 ≤ i by grind) (show 0 ≤ r-i by grind)
  exact Rat.mul_nonneg (Rat.mul_nonneg hp (by grind)) (by grind)

theorem rootMoment (r s g : Rat) :
   let U := 24*(r^2+1)
   let V := 8*r*(r^2+11)
   g*U*(r-1)*(r-2)*(r-3)+
   (4*g*U+3*(s^2-g)*(V-U))*(r-2)*(r-3)+
   6*(2*g-s^2)*(2*U-V)*(r-3)+
   (3*s^2-6*g)*(3*V-6*U)=
      24*r*(r-2)*(r-3)*((r*(r-1)+6)*s^2+2*r*g) := by
  dsimp
  grind

theorem symmetric (r d : Rat) :
   (r^2+1)*d*(r+d)*(r+d+1)*(r+d+2) +
   (4*(r^2+1)+r*(r^2+11))*d*(d-1)*(r+d)*(r+d+1) +
   (r^2+1)*d*(d-1)*(d-2)*(r+d) =
    d^2*(r+d)^2*(r+1)*(r+2)*(r+3)-2*d*(d+r)*r*(r+2)*(r+3) := by
  grind

theorem fourthWeyl (r i j k l : Rat) :
  i*(r-j)*k*(r-l)+i*(r-k)*j*(r-l)+i*(r-l)*j*(r-k) =
       i*(r-l)*(r*(2*j+k)-3*j*k) := by
  grind

theorem fourthFactor (r j k : Rat) :
   let u := r*(2*j+k)-3*j*k
   (r^2-3*r+3)*u-3*(r-1)*(r^2-u)=r^2*(u-3*(r-1)) := by
  dsimp
  grind
#print axioms signal
#print axioms reserve
#print axioms anchor
#print axioms weightMoment
#print axioms fourthGap
#print axioms fourthAlt
#print axioms fourthPositive
#print axioms secondDiag
#print axioms secondEdge
#print axioms secondInterp
#print axioms secondEndInterp
#print axioms secondDiagNN
#print axioms secondEndNN
#print axioms secondNN
#print axioms firstNN
#print axioms rootMoment
#print axioms symmetric
#print axioms fourthWeyl
#print axioms fourthFactor
end Kummer.Reserve
