import SecondPoleLinkLowProjection

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

variable {R : Type} [CommRing R] [Nontrivial R]

def shiftOrigin (V P : R[X]) := C (-(P.coeff 11))*X^3-C (P.coeff 8-V.coeff 5*P.coeff 11)

def shiftFirst (T V W P : R[X]) := 0-W*P-T*shiftOrigin V P

def shiftNext (V W P L : R[X]) := 0-W*L-W*shiftOrigin V P

def shiftColumn (T P : R[X]) (j : ℕ) :=
  0-X^(j+1)*P+C (P.coeff 11)*(X^j*T)

def shiftCross (V W P L : R[X]) (j : ℕ) :=
  0-C 2*(X^(j+1)*L)+C (P.coeff 11)*(X^j*W)-X^(j+1)*shiftOrigin V P

def shiftTail (V W P : R[X]) (t c s r : R) :=
  let S := small c s r
  let Q := 0-C (s*P.coeff 11)*X-C (r*P.coeff 11)
  let J := 0-C (3*c*t^2)*W-C (2*t)*(S*S)-S*Q-C (c*t)*shiftOrigin V P-
    C (s^2)*(C t*W+S)
  J

/-- Separate every power of the displacement.  The final error has
degree at most four and therefore drops from the pure sixth and fifth cuts. -/
theorem shift_full_remainder {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let U := shiftPair s r
    let Z := Y%ₘdFactor T W t c s r
    let J := shiftTail V W P t c s r
    J.natDegree≤4 ∧
      Z=Y%ₘT+C t*shiftFirst T V W P+C (t^2)*shiftNext V W P L-
        C (t^3)*(W*W)-C c*P-C (2*c*t)*L+
        C s*shiftColumn T P 1+C r*shiftColumn T P 0+
        C (s*t)*shiftCross V W P L 1+C (r*t)*shiftCross V W P L 0-
        C (3*t^2)*(W*U)+C (2*c)*(U*V)+C (c^2)*V+
        C (s^2)*(X^4*V-T)+C (2*s*r)*(X^3*V)+C (r^2)*(X^2*V)+J := by
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let S := small c s r
  let Q := 0-C (s*P.coeff 11)*X-C (r*P.coeff 11)
  let J := 0-C (3*c*t^2)*W-C (2*t)*(S*S)-S*Q-C (c*t)*shiftOrigin V P-
    C (s^2)*(C t*W+S)
  have hw : W.natDegree≤4 := (w_top hy ht).degree.le
  have he : S.natDegree≤2 := small_bound _ _ _
  have hq : Q.natDegree≤1 := by unfold Q;compute_degree!
  have hh : (shiftOrigin V P).natDegree≤3 := by unfold shiftOrigin;compute_degree!
  have hj : J.natDegree≤4 := by
    unfold J
    exact bound_sub_same (bound_sub_same (bound_sub_same (bound_sub_same
      (bound_sub_same (by simp) ((natDegree_C_mul_le ..).trans hw))
      ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by omega))))
      (natDegree_mul_le.trans (by omega))) ((natDegree_C_mul_le ..).trans (by omega)))
      ((natDegree_C_mul_le ..).trans
        (bound_add_same ((natDegree_C_mul_le ..).trans hw) (by omega)))
  refine ⟨hj,?_⟩
  have h := (three_low_slots hy ht hl h10 h9 t c s r).2.2.2
  dsimp only at h ⊢
  rw [h]
  unfold shiftTail shiftFirst shiftNext shiftColumn shiftCross shiftOrigin dFactor small shiftPair
  simp only [map_sub,map_neg,map_mul,map_pow,map_ofNat]
  ring

#print axioms shiftOrigin
#print axioms shiftFirst
#print axioms shiftNext
#print axioms shiftColumn
#print axioms shiftCross
#print axioms shiftTail
#print axioms shift_full_remainder
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
