import MAISO4Profile

/-! # A supporting plane for the exact squared-hinge average -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q b z g t : ℝ}

theorem touch_relu (x y : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    z^2*relu x^2 + 2*z*relu x*(y-z*x) ≤ relu y^2 := by
  have he : 0 ≤ z*relu x := mul_nonneg hz (le_max_left ..)
  have hh : relu x*x = relu x^2 := by rw [mul_comm,relu_hom]
  linarith only [sq_nonneg (relu y-z*relu x),mul_le_mul_of_nonneg_left
    (show y ≤ relu y from le_max_right ..) he,congrArg (fun t => z^2*t) hh]

theorem pos_contact (q c b : ℝ) (hz : 0 ≤ z) (he : g+t = -2*z) :
    z^2*pos2 q (-1) (-1) c + (2*z*(b-z*c))*lag q c ≤ pos2 q g t b := by
  let p := fun x y : ℝ => relu (g*y+(t*x+b))^2
  have hp : Continuous p.uncurry := by unfold p Function.uncurry relu;fun_prop
  have h₁ : 2 * (z^2*pos2 q (-1) (-1) c + (2*z*(b-z*c))*lag q c) ≤
      mean q p + mean q (fun x y => p y x) := by
    unfold pos2 lag
    rw [←mean_smul,←mean_smul,←mean_add _ (by unfold Function.uncurry relu;fun_prop)
      (by unfold Function.uncurry relu;fun_prop),←mean_smul,
      ←mean_add _ hp (by unfold p Function.uncurry relu;fun_prop)]
    refine mean_mono _ (by unfold Function.uncurry relu;fun_prop)
      (by unfold p Function.uncurry relu;fun_prop) ?_
    intro x _ y _
    rw [show (-1:ℝ)*y+(-1*x+c)=c-x-y by ring]
    unfold p
    linarith only [touch_relu (c-x-y) (g*y+(t*x+b)) hz,
      touch_relu (c-x-y) (g*x+(t*y+b)) hz,
      congrArg (fun s => z*relu (c-x-y)*(x+y)*s) he]
  rw [←mean_swap q hp] at h₁
  change _ ≤ mean q p
  linarith only [h₁]

def tailLoss (q : ℝ) :=
  (1-q)*pos2 q (-1) (-1) (offset q)+q/4*(offset q-q)^2

theorem tail_upper (hq : 0 < q) (hu : q < 1) :
    tailLoss q ≤ q^3/4 := by
  obtain ⟨_,_,he⟩ := offset_spec hq hu
  have hh := pos_contact (g:=-1) (t:=-1) q (offset q) 0
    (show (0:ℝ) ≤ 1 from zero_le_one) (by norm_num)
  have hn : pos2 q (-1) (-1) 0 ≤ 0 := by
    refine le_trans ?_ (mean_const hq.le hu.le 0).le
    refine mean_mono q (by unfold Function.uncurry relu;fun_prop) continuous_const ?_
    intro x hx y hy
    rw [relu,max_eq_left (by linarith [hx.1,hy.1])]
    norm_num
  unfold tailLoss
  unfold equation at he
  linarith only [mul_le_mul_of_nonneg_left (hh.trans hn) (sub_nonneg.mpr hu.le),
    congrArg (fun s => offset q*s) he, mul_nonneg hq.le (sq_nonneg (offset q))]

#print axioms pos_contact
#print axioms tail_upper

end
end MAIS.O4.Endpoint
