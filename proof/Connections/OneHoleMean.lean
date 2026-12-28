module

public import Connections.OneHoleQuadratics

/-! With a missing cubic pivot, the final condition on the difference
of squares is affine in one free coefficient. Choose its multiplier to
be 2 by fixing the quadratic coefficient of N. -/

public section

namespace MultiplicationBudget.OneHole
open Polynomial
noncomputable section

theorem represent_root {J : ℝ[X]} {a b : ℝ} (hd : J.natDegree ≤ 10) (lc : J.coeff 10 = 1)
    (sign : 0 < 2*(b + a*(J.coeff 9/2)) + (J.coeff 9/2)^2 - J.coeff 8) :
    ∃ M N : ℝ[X], Fits a b M ∧ Fits a b N ∧ Fits a b (J-M^2+N^2) := by
  let p := J.coeff 9/2
  let h := b + a*p
  let D := 2*h + p^2 - J.coeff 8
  let n := Real.sqrt D
  have ns : n^2 = D := Real.sq_sqrt sign.le
  let t := n*(a^2+b)+1
  let x := (J.coeff 7 - 2*h*p + 2*a*n^2)/2
  let y := (J.coeff 6 - 2*x*p - h^2 + 2*t*n + (a*n)^2)/2
  let e₃ := J.coeff 3 - 2*y*x
  let e₄ := J.coeff 4 - 2*y*h - x^2 + t^2
  let e₅ := J.coeff 5 - 2*y*p - 2*x*h + 2*t*(a*n)
  let z := (a*e₄+b*e₅-e₃)/2
  let M : Terms := ⟨1,p,h,x,y,0⟩
  let N : Terms := ⟨0,n,a*n,t,z,0⟩
  refine ⟨M.poly, N.poly, M.fit ?_, N.fit ?_, ?_⟩
  · dsimp [M,h]; ring
  · dsimp [N]; ring
  let E := J - M.poly^2 + N.poly^2
  have bound : E.natDegree ≤ 10 := (natDegree_add_le ..).trans
    (max_le ((natDegree_sub_le ..).trans (max_le hd M.deg2)) N.deg2)
  have formula (i : ℕ) (l : 3 ≤ i) (u : i ≤ 10) :
      E.coeff i = J.coeff i - M.row i + N.row i := by
    rw [show E = J - M.poly^2 + N.poly^2 from rfl, coeff_add, coeff_sub,
        M.square i l u, N.square i l u]
  change Fits a b E
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases large : 10 < i
    · exact coeff_eq_zero_of_natDegree_lt (bound.trans_lt large)
    have small : i ≤ 10 := le_of_not_gt large
    rw [formula i (by omega) small]
    interval_cases i <;> simp only [M, N, Terms.row]
    · unfold y; ring
    · unfold x; ring
    · rw [ns]; unfold D; ring
    · unfold p; ring
    · rw [lc]; ring
  · rw [formula 3 (by decide) (by decide), formula 4 (by decide) (by decide),
        formula 5 (by decide) (by decide)]
    simp only [M, N, Terms.row]
    have ht : t = n*(a^2+b)+1 := rfl
    have hz : 2*z = a*e₄ + b*e₅ - e₃ := by unfold z; ring
    unfold e₃ e₄ e₅ at hz
    linear_combination hz + 2*z * ht

end
end MultiplicationBudget.OneHole
