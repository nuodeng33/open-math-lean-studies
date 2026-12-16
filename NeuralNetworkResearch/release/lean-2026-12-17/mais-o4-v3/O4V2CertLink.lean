import O4V2CapTails
import O4V2CertTree
/-! # The packed inequality is an inequality for the actual clipped row -/
open Set
namespace MAIS.O4.V2.Cert
noncomputable section
open Slice

def mag (i : Bool) (y : ℝ) : ℝ := if i then -y else y
def off (i j : Bool) (y z t : ℝ) := (if i then y else 0)+(if j then z else 0)-t

def R (k : ℕ) (K L : ℝ) (i j : Bool) (y z t r : ℝ) :=
  let a := relu (r-t)
  let b := relu (r+y-t)
  let c := relu (r+z-t)
  let d := relu (r+y+z-t)
  (K * (y*z*pick i (pick j a c) (pick j b d) ^ k) +
     L * (z*pick j b d ^ (k+1) + y*pick i c d ^ (k+1)) + d^(k+2) + a^(k+2)) -
    (L * (z*pick j a c ^ (k+1) + y*pick i a b ^ (k+1)) + b^(k+2) + c^(k+2))

set_option maxHeartbeats 3000000 in
theorem rtwo (i j : Bool) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (t r : ℝ) :
    R 2 108 12 i j y z t r =
      192 * (y*z) * vertex 2 (mag i y) (mag j z) (r + off i j y z t) := by
  cases i <;> cases j <;> simp [R,mag,off,pick,vertex] <;> field_simp <;> ring

set_option maxHeartbeats 3000000 in
theorem rthree (i j : Bool) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (t r : ℝ) :
    R 3 180 15 i j y z t r =
      320 * (y*z) * vertex 3 (mag i y) (mag j z) (r + off i j y z t) := by
  cases i <;> cases j <;> simp [R,mag,off,pick,vertex] <;> field_simp <;> ring

def den (y z : ℝ) := (1+4*y^2)*(1+4*z^2)
def lower (y z : ℝ) :=
  88337317460 + 302635953744*(y^2+z^2) + 1007690550560*(y^2*z^2)

theorem abstractScore {y z a b c d e f g h : ℝ} {i j : Bool}
    (hs : score i j 1 y z a b c d e f g h) :
    let P2 (a b c d : ℝ) :=
       (108 * (y*z*(pick i (pick j a c) (pick j b d))^2) +
         12 * (z*(pick j b d)^3 + y*(pick i c d)^3) + d^4 + a^4) -
       (12 * (z*(pick j a c)^3 + y*(pick i a b)^3) + b^4 + c^4)
    let P3 (a b c d : ℝ) :=
       (180 * (y*z*(pick i (pick j a c) (pick j b d))^3) +
         15 * (z*(pick j b d)^4 + y*(pick i c d)^4) + d^5 + a^5) -
       (15 * (z*(pick j a c)^4 + y*(pick i a b)^4) + b^5 + c^5)
    let D := P3 e f g h - P3 a b c d
    1000000000000 * den y z * (5 * P2 e f g h - D)^2 ≤
      15360 * ((y*z) * lower y z) * (15 * P2 a b c d + D) := by
  have alg {p q r s t v w x l k : ℝ}
      (hm : k*((5*r+(x+t))-(5*s+(w+v)))^2 ≤ l*((15*p+(w+v))-(15*q+(x+t)))) :
      k*(5*(r-s)-((w-x)-(t-v)))^2 ≤ l*(15*(p-q)+((w-x)-(t-v))) := by
    rw [show 5*(r-s)-((w-x)-(t-v)) = (5*r+(x+t))-(5*s+(w+v)) by ring,
        show 15*(p-q)+((w-x)-(t-v)) = (15*p+(w+v))-(15*q+(x+t)) by ring]
    exact hm
  simp only [score,one_pow,one_mul,mul_one] at hs
  exact alg hs

theorem scoreClear {y z t : ℝ} {i j : Bool} (hy : 0 < y) (hz : 0 < z)
    (hs : score i j 1 y z (relu (0-t)) (relu (y-t)) (relu (z-t)) (relu (y+z-t))
      (relu (1-t)) (relu (1+y-t)) (relu (1+z-t)) (relu (1+y+z-t))) :
    let u := mag i y
    let v := mag j z
    let w := off i j y z t
    (1000000000000 * den y z) * crossScore u v w ^ 2 ≤ lower y z * sqScore u v w := by
  have h := abstractScore hs
  have h' : 1000000000000 * den y z *
      (5*R 2 108 12 i j y z t 1 - (R 3 180 15 i j y z t 1 - R 3 180 15 i j y z t 0))^2 ≤
      15360 * ((y*z) * lower y z) *
      (15*R 2 108 12 i j y z t 0 + (R 3 180 15 i j y z t 1 - R 3 180 15 i j y z t 0)) := by
    simp only [R,zero_add]
    exact h
  rw [rtwo i j hy hz,rtwo i j hy hz,rthree i j hy hz,rthree i j hy hz,zero_add] at h'
  dsimp only
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (7680*(y*z))^2)
  unfold crossScore sqScore
  convert h' using 1 <;> ring

#print axioms scoreClear
end
end MAIS.O4.V2.Cert

