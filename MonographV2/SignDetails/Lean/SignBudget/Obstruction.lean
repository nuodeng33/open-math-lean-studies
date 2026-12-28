module

public import SignBudget.Peel

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

namespace Four

/-- The coefficient of order nine in a formal square root, multiplied
by 65536 and homogenized to degree nine. -/
def obstruction (p16 p15 p14 p13 p12 p11 p10 p9 p8 p7 : ℝ) : ℝ :=
  32768*p16^8*p7
  - 16384*p16^7*p15*p8
  - 16384*p16^7*p14*p9
  + 12288*p16^6*p15^2*p9
  - 16384*p16^7*p13*p10
  + 24576*p16^6*p15*p14*p10
  - 10240*p16^5*p15^3*p10
  - 16384*p16^7*p12*p11
  + 24576*p16^6*p15*p13*p11
  + 12288*p16^6*p14^2*p11
  - 30720*p16^5*p15^2*p14*p11
  + 8960*p16^4*p15^4*p11
  + 12288*p16^6*p15*p12^2
  + 24576*p16^6*p14*p13*p12
  - 30720*p16^5*p15^2*p13*p12
  - 30720*p16^5*p15*p14^2*p12
  + 35840*p16^4*p15^3*p14*p12
  - 8064*p16^3*p15^5*p12
  + 4096*p16^6*p13^3
  - 30720*p16^5*p15*p14*p13^2
  + 17920*p16^4*p15^3*p13^2
  - 10240*p16^5*p14^3*p13
  + 53760*p16^4*p15^2*p14^2*p13
  - 40320*p16^3*p15^4*p14*p13
  + 7392*p16^2*p15^6*p13
  + 8960*p16^4*p15*p14^4
  - 26880*p16^3*p15^3*p14^3
  + 22176*p16^2*p15^5*p14^2
  - 6864*p16*p15^7*p14
  + 715*p15^9

def obstructionAt (p : Poly) : ℝ :=
  obstruction (p.coeff 16) (p.coeff 15) (p.coeff 14) (p.coeff 13) (p.coeff 12)
    (p.coeff 11) (p.coeff 10) (p.coeff 9) (p.coeff 8) (p.coeff 7)

private theorem square (p : Poly) (a : ℝ) (H R : Poly)
    (hH : H.natDegree ≤ 8) (hR : R.natDegree ≤ 6) (hp : p = C a * H^2 + R) :
    obstructionAt p = 0 := by
  have co (j : ℕ) (hj : 7 ≤ j) : p.coeff j =
      a * ∑ k ∈ Finset.range (j+1), H.coeff k * H.coeff (j-k) := by
    rw [hp, coeff_add, coeff_eq_zero_of_natDegree_lt (show R.natDegree < j by omega),
      add_zero, coeff_C_mul, sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hi (i : ℕ) (h : 8 < i) : H.coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  unfold obstructionAt
  rw [co 16 (by decide), co 15 (by decide), co 14 (by decide), co 13 (by decide), co 12 (by decide),
    co 11 (by decide), co 10 (by decide), co 9 (by decide), co 8 (by decide), co 7 (by decide)]
  norm_num [Finset.sum_range_succ, hi 16 (by decide), hi 15 (by decide), hi 14 (by decide), hi 13 (by decide), hi 12 (by decide), hi 11 (by decide), hi 10 (by decide), hi 9 (by decide)]
  unfold obstruction
  ring

theorem necessary {p : Poly} (hp : Feasible 4 p) : obstructionAt p = 0 := by
  rcases peel (m := 1) hp with hd | ⟨a,H,R,hH,hR,hp'⟩
  · have h16 := coeff_eq_zero_of_natDegree_lt (show p.natDegree < 16 by omega)
    have h15 := coeff_eq_zero_of_natDegree_lt (show p.natDegree < 15 by omega)
    simp [obstructionAt,obstruction,h16,h15]
  · exact square p a H R hH.bound hR hp'

end Four
end SignBudget
