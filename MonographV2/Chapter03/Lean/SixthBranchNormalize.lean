import SixthBranchTransform
import SixthBranchPairs

/-! Identify the actual ordered labels and the coefficient vector used
for the two polynomial charts. The scalar o is auxiliary. Its square
is the normalized fourth slot V and its product with w is ρ³ y₂₉. -/
namespace MF25.ReflectionSixthPacket.Source
open Polynomial MultiplicationBudget MultiplicationBudget.OrderedB MultiplicationBudget.BRowBridge
open _root_.MF25.ReflectionSixthPacket.Dilation Chart Lift
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 28000
variable {E : Type} [Field E] [CharZero E]

def ratios (y : AffineB.Labels E) (h : E) : AffineB.Labels E :=
  fun i => if i.val%2=0 then y i else y i/h

def weights (y : AffineB.Labels E) (Z o w : E) : AffineB.Labels E :=
  fun i => if i.val%2=0 then Z^((32-i.val)/2)*y i
    else o*w*Z^((29-i.val)/2)*y i

def blanks (x : Column E) (o : E) : RowInput E :=
  ⟨x 0,x 1*o,x 2,1,o,0,x 6,0,x 8+2/27,x 3,x 9*o⟩

def core (y : AffineB.Labels E) (Z : E) (x : Column E) (o : E) :=
  equations (NormalB.target (weights y Z o (x 10))) (blanks x o) (x 5) (o*x 7)

def unpack (a : Normal E) : Column E :=
  ![a.a,a.b,a.d,a.s,a.V,a.e,a.t,a.p,a.c,a.r,a.w]

omit [CharZero E] in
theorem coefficients (y : AffineB.Labels E) (i : Fin 31) :
    (NormalB.target y).coeff i.val=y i := by
  rw [NormalB.target,coeff_add,coeff_X_pow,NormalB.series_get,ite_eq_right (by omega),zero_add]

omit [CharZero E] in
theorem scaled_labels {ρ h o w : E} (y : AffineB.Labels E) (hh : h≠0) (hρ : ρ≠0)
    (eq : o*w=ρ^3*h) :
    scale ρ 32 (NormalB.target y)=NormalB.target (weights (ratios y h) (ρ^2) o w) := by
  have e : ∀ i : Fin 31,
      (scale ρ 32 (NormalB.target y)).coeff i.val=weights (ratios y h) (ρ^2) o w i := by
    intro i
    rw [exact_slot hρ 32 i.val (by omega),coefficients]
    unfold weights ratios
    by_cases ei : i.val%2=0
    · rw [ite_eq_left ei,ite_eq_left ei,←pow_mul,show 2*((32-i.val)/2)=32-i.val by omega]
    · rw [ite_eq_right ei,ite_eq_right ei,eq,←pow_mul,
        show 32-i.val=3+2*((29-i.val)/2) by omega,pow_add]
      field_simp
  have left := centered hρ (NormalB.target_top y) (by decide)
  rw [←NormalB.centered_series left]
  exact congrArg NormalB.target (funext e)

omit [CharZero E] in
theorem normalized_o {ρ h : E} {a : Normal E}
    (hρ : ρ≠0) (hw : a.w≠0) (rel : Rel h (ρ^2) a) :
    let o := ρ^7*(recover h (ρ^2) a).G
    o*a.w=ρ^3*h ∧ o^2=a.V := by
  let o := ρ^7*(recover h (ρ^2) a).G
  have e : o*a.w=ρ^3*h := by
    unfold o
    change ρ^7*(h/((ρ^2)^2*a.w))*a.w=_
    field_simp
  refine ⟨e,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hw)
  change a.w^2*o^2=_
  rw [←mul_pow,mul_comm a.w,e]
  exact (show (ρ^3*h)^2=h^2*(ρ^2)^3 by ring).trans rel

omit [CharZero E] in
theorem normal_slots {ρ : E} (h : E) (a : Normal E) (hρ : ρ≠0) :
    let o := ρ^7*(recover h (ρ^2) a).G
    scaledInputs ρ (Constant.rowInput h (ρ^2) a)=blanks (unpack a) o ∧
    ρ^9*(recover h (ρ^2) a).P=o*a.p := by
  let G := h/((ρ^2)^2*a.w)
  change RowInput.mk (ρ^2*(a.a/ρ^2)) (ρ^3*(a.b*(ρ^2)^2*G)) (ρ^4*(a.d/(ρ^2)^2))
    (ρ^6*((ρ^2)^3)⁻¹) (ρ^7*G) 0 (ρ^8*(a.t/(ρ^2)^4)) 0
    (ρ^12*((a.c+2/27)/(ρ^2)^6)) (ρ^10*(a.s/(ρ^2)^5)) (ρ^11*(a.r*G/(ρ^2)^2))=
    RowInput.mk a.a (a.b*(ρ^7*G)) a.d 1 (ρ^7*G) 0 a.t 0 (a.c+2/27) a.s (a.r*(ρ^7*G)) ∧
    ρ^9*(a.p*G/ρ^2)=ρ^7*G*a.p
  constructor
  · congr 1 <;> field_simp
  · field_simp

theorem core_iff {ρ h : E} (y : AffineB.Labels E) (hh : h≠0) (hρ : ρ≠0)
    (a : Normal E) (he : a.e≠0) (hw : a.w≠0) (rel : Rel h (ρ^2) a) :
    let o := ρ^7*(recover h (ρ^2) a).G
    o≠0 ∧ o^2=a.V ∧
    (Constant.normalizedEleven (NormalB.target y) h (ρ^2) a ↔
      core (ratios y h) (ρ^2) (unpack a) o=0) := by
  obtain ⟨m,sq⟩ := normalized_o hρ hw rel
  obtain ⟨eq,p⟩ := normal_slots h a hρ
  refine ⟨left_ne_zero_of_mul (m.trans_ne (mul_ne_zero (pow_ne_zero _ hρ) hh)),sq,?_⟩
  rw [Dilation.physical hρ (NormalB.target_top y) h a he,scaled_labels y hh hρ m,eq,p]
  rfl

theorem take_root [IsAlgClosed E] {h Z : E} (y : AffineB.Labels E) (hh : h≠0) (nz : Z≠0)
    (a : Normal E) (he : a.e≠0) (hw : a.w≠0) (rel : Rel h Z a) :
    ∃ o : E, o≠0 ∧ o^2=a.V ∧
      (Constant.normalizedEleven (NormalB.target y) h Z a ↔ core (ratios y h) Z (unpack a) o=0) := by
  obtain ⟨ρ,rfl⟩ := IsAlgClosed.exists_pow_nat_eq Z (by decide : 0<2)
  have n : ρ≠0 := fun z => nz (by rw [z];simp)
  exact ⟨_,core_iff y hh n a he hw rel⟩

#print axioms scaled_labels
#print axioms normalized_o
#print axioms normal_slots
#print axioms core_iff
#print axioms take_root
end
end MF25.ReflectionSixthPacket.Source
