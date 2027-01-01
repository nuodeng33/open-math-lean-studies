import FermatLaneNewton
import Mathlib.Tactic.LinearCombination

namespace FermatLane

variable {R : Type*} [CommRing R]
variable (x0 x1 x2 x3 x4 : R)

def pSum (r : ℕ) (xs : List R) := (xs.map (fun x => x^r)).sum

def e1 := x0 + x1 + x2 + x3 + x4
def e2 := x0*x1 + x0*x2 + x1*x2 + x0*x3 + x1*x3 + x2*x3 + x0*x4 + x1*x4 + x2*x4 + x3*x4
def e3 := x0*x1*x2 + x0*x1*x3 + x0*x2*x3 + x1*x2*x3 + x0*x1*x4 + x0*x2*x4 + x1*x2*x4 + x0*x3*x4 + x1*x3*x4 + x2*x3*x4
def e4 := x0*x1*x2*x3 + x0*x1*x2*x4 + x0*x1*x3*x4 + x0*x2*x3*x4 + x1*x2*x3*x4
def e5 := x0*x1*x2*x3*x4

set_option maxHeartbeats 600000 in
theorem ps_1 :
    pSum 1 [x0,x1,x2,x3,x4] = p1 (e1 x0 x1 x2 x3 x4) := by
  simp only [pSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  unfold p1 e1
  ring

set_option maxHeartbeats 600000 in
theorem ps_2 :
    pSum 2 [x0,x1,x2,x3,x4] = p2 (e1 x0 x1 x2 x3 x4)
      (e2 x0 x1 x2 x3 x4) := by
  simp only [pSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  unfold p2 p1 e1 e2
  ring

set_option maxHeartbeats 600000 in
theorem ps_3 :
    pSum 3 [x0,x1,x2,x3,x4] = p3 (e1 x0 x1 x2 x3 x4)
      (e2 x0 x1 x2 x3 x4)
      (e3 x0 x1 x2 x3 x4) := by
  simp only [pSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  unfold p3 p2 p1 e1 e2 e3
  ring

set_option maxHeartbeats 600000 in
theorem ps_4 :
    pSum 4 [x0,x1,x2,x3,x4] = p4 (e1 x0 x1 x2 x3 x4)
      (e2 x0 x1 x2 x3 x4)
      (e3 x0 x1 x2 x3 x4)
      (e4 x0 x1 x2 x3 x4) := by
  simp only [pSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  unfold p4 p3 p2 p1 e1 e2 e3 e4
  ring

set_option maxHeartbeats 600000 in
theorem ps_5 (he : e5 x0 x1 x2 x3 x4 = 1) :
    pSum 5 [x0,x1,x2,x3,x4] = p5 (e1 x0 x1 x2 x3 x4)
      (e2 x0 x1 x2 x3 x4)
      (e3 x0 x1 x2 x3 x4)
      (e4 x0 x1 x2 x3 x4) := by
  simp only [pSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  unfold p5 p4 p3 p2 p1 e1 e2 e3 e4
  unfold e5 at he
  linear_combination 5 * he

end FermatLane
