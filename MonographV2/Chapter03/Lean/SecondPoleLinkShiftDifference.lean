import SecondPoleLinkShiftGrade

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

variable {R : Type} [CommRing R] [Nontrivial R]

def dispRest (Y T : R[X]) (t c : R) (j : ℕ) :=
  cut (vOf Y T) (Y%ₘdFactor T (wOf Y T) t c 0 0) j

/-- The top three differences require no asymptotic approximation. -/
theorem disp_top_difference {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) (hr : r^2=0)
    (hz : ∀ j : ℕ, j=9 ∨ j=10 ∨ j=11 → (Y%ₘdFactor T (wOf Y T) t c s r).coeff j=0) :
    let V := vOf Y T
    let W := wOf Y T
    let P := pOf Y T
    let e := P.coeff 11
    let M := dispRest Y T t c
    M 11+s*e*W.coeff 2+2*s*r=0 ∧
    M 10+2*c*s-W.coeff 2*s^2-s*(P.coeff 8-T.coeff 9*e)+r*W.coeff 2*e=0 ∧
    M 9+2*c*r-W.coeff 1*s^2+2*V.coeff 6*s*r-s*(P.coeff 7-e*T.coeff 8)-
      r*P.coeff 8+r*e*T.coeff 9=0 := by
  let V := vOf Y T
  let Z := Y%ₘdFactor T (wOf Y T) t c 0 0
  have hv : Centered V 8 := v_top hy ht
  have hm (j : ℕ) (hj : 8<j) : dispRest Y T t c j=Z.coeff j := by
    change Z.coeff j-Z.coeff 8*V.coeff j=Z.coeff j
    rw [coeff_eq_zero_above hv.degree.le hj,mul_zero,sub_zero]
  obtain ⟨a,b,d,_⟩ := three_low_slots hy ht hl h10 h9 t c s r
  obtain ⟨a',b',d',_⟩ := three_low_slots hy ht hl h10 h9 t c 0 0
  rw [hz 11 (by decide)] at a
  rw [hz 10 (by decide),hr] at b
  rw [hz 9 (by decide)] at d
  dsimp only
  rw [hm _ (by decide : 8<11),hm _ (by decide : 8<10),hm _ (by decide : 8<9)]
  unfold Z
  exact ⟨by linear_combination a'-a,by linear_combination b'-b,by linear_combination d'-d⟩

theorem disp_middle_difference {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) (j : ℕ) (hj : j=5 ∨ j=7)
    (hz : let F := shiftForm T (vOf Y T) (wOf Y T) (pOf Y T) (lOf Y T) (Y%ₘT) j
      F.row t c s r ((lOf Y T).coeff j) (if j=6 then s else if j=5 then r else 0)=0) :
    let V := vOf Y T
    let F := shiftForm T V (wOf Y T) (pOf Y T) (lOf Y T) (Y%ₘT) j
    let M := dispRest Y T t c
    M j-(V.coeff (j-2)-V.coeff 6*V.coeff j)*M 10-V.coeff (j-1)*M 9+
      s*(F.U+t*F.Xs)+r*(F.V+t*F.Xr)+s*r*F.Z-s^2*(lOf Y T).coeff j-
      3*t^2*(if j=5 then r else 0)=0 := by
  let V := vOf Y T
  have hv : Centered V 8 := v_top hy ht
  have hm (j : ℕ) (hj : 8<j) : dispRest Y T t c j=(Y%ₘdFactor T (wOf Y T) t c 0 0).coeff j := by
    unfold dispRest cut
    rw [coeff_eq_zero_above hv.degree.le hj,mul_zero,sub_zero]
  have hd : cut V (X^2*V) j=V.coeff (j-2)-V.coeff 6*V.coeff j := by
    rw [cut,coeff_X_pow_mul',ite_eq_left (by omega : 2≤j),coeff_X_pow_mul',ite_eq_left (by decide : 2≤8)]
  have hb : cut V (X*V) j=V.coeff (j-1) := by
    rw [cut,←pow_one (X:R[X]),coeff_X_pow_mul',ite_eq_left (by omega : 1≤j),
      coeff_X_pow_mul',ite_eq_left (by decide : 1≤8),show V.coeff (8-1)=0 from hv.prev (by decide),
      zero_mul,sub_zero]
  have h := shift_form_identity hy ht hl h10 h9 t c 0 0 (by simp) j (by omega)
  dsimp only at h hz ⊢
  rw [hd,hb,←hm 10 (by decide),←hm 9 (by decide)] at h
  have hj6 : j≠6 := by omega
  have h00 : (if j=5 then (0:R) else 0)=0 := by split <;> rfl
  simp only [ShiftForm.row,ite_eq_right hj6,h00] at h hz
  unfold dispRest at h ⊢
  linear_combination hz-h

#print axioms dispRest
#print axioms disp_top_difference
#print axioms disp_middle_difference
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
