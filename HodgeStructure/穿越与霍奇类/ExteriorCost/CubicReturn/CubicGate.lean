import CubicLink

namespace CubicReturn

theorem threshold {v w b : ℝ} (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hcost : 3*v^2 + w^2 < 3*b^2) (hlim : b^2 + 2*b^3 ≤ 1) :
    v^2 + 2*v^3 + v*w^2 < 1 := by
  have hlt : v < b := by nlinarith [sq_nonneg w]
  have h : 0 < b+v+2*b^2-b*v-v^2 := by
    nlinarith [mul_nonneg (show 0 ≤ b-v by linarith) (show 0 ≤ 2*b+v by linarith)]
  have hh := mul_pos (sub_pos.mpr hlt) h
  nlinarith [mul_le_mul_of_nonneg_left hcost.le hv]

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem produce (r : Root I J) {x : Leaf I K L} {y : Leaf J K L}
    (s : Signs I J K L) {v w b : ℝ} (hr : mass r.a = v^2)
    (hx : LeafNorm x v w) (hy : LeafNorm y v w) (hv : 0 ≤ v)
    (hb : 0 ≤ b) (hlim : b^2 + 2*b^3 ≤ 1) (hgate : x.total < 1 + 3*b^2) :
    0 < link r x y s := by
  rw [total_norm hx] at hgate
  have ht := threshold hv hb (show 3*v^2+w^2 < 3*b^2 by linarith) hlim
  have hu := (smallTriple r s hr hx hy hv).trans_lt ht
  linarith [(abs_lt.mp hu).1]

theorem rationalGate (r : Root I J) {x : Leaf I K L} {y : Leaf J K L}
    (s : Signs I J K L) {v w : ℝ} (hr : mass r.a = v^2)
    (hx : LeafNorm x v w) (hy : LeafNorm y v w) (hv : 0 ≤ v)
    (hgate : 43552*x.total < 100000) : 0 < link r x y s := by
  apply produce (b := 6572981/10000000) r s hr hx hy hv
  · norm_num
  · norm_num
  · linarith

theorem halfGate (r : Root I J) {x : Leaf I K L} {y : Leaf J K L}
    (s : Signs I J K L) {v w : ℝ} (hr : mass r.a = v^2)
    (hx : LeafNorm x v w) (hy : LeafNorm y v w) (hv : 0 ≤ v)
    (hgate : x.total ≤ 2) : 0 < link r x y s :=
  rationalGate r s hr hx hy hv (by linarith)

end CubicReturn
