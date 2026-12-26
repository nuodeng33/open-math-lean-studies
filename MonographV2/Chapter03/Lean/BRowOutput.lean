import BRowLastFactor
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
set_option maxHeartbeats 1000000

def secV (Y : R[X]) (w : RowInput R) := vOf Y (sectionT Y w)
def secW (Y : R[X]) (w : RowInput R) := wOf Y (sectionT Y w)
def secC (Y : R[X]) (w : RowInput R) := cFactor (secV Y w) (secW Y w) w.x w.u
def secD (Y : R[X]) (w : RowInput R) := dFactor (sectionT Y w) (secW Y w) w.t w.c w.s w.r
def secQuot (Y : R[X]) (w : RowInput R) := Y /ₘ secD Y w
def secLast (Y : R[X]) (w : RowInput R) := secQuot Y w /ₘ secC Y w
def secS (Y : R[X]) (w : RowInput R) := secQuot Y w %ₘ secC Y w
def secR (Y : R[X]) (w : RowInput R) := Y %ₘ secD Y w
def secU (Y : R[X]) (w : RowInput R) := secLast Y w - secD Y w - C w.x*secC Y w
def secBeta (Y : R[X]) (w : RowInput R) := (secR Y w).coeff 8
def secRsub (Y : R[X]) (w : RowInput R) := secR Y w - C (secBeta Y w)*secC Y w

lemma secC_center {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) : Centered (secC Y w) 8 :=
  cFactor_center (v_top hy (section_center Y w)) _ _
lemma secD_center {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) : Centered (secD Y w) 12 :=
  dFactor_center (section_center Y w) (w_top hy (section_center Y w)) _ _ _ _
lemma secS_bound {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) : (secS Y w).natDegree<8 :=
  rem_bound (secC_center hy w).monic (secC_center hy w).degree (by decide)
lemma secR_bound {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) : (secR Y w).natDegree<12 :=
  rem_bound (secD_center hy w).monic (secD_center hy w).degree (by decide)

omit [Nontrivial R] in
lemma sec_raw_decompose (Y : R[X]) (w : RowInput R) :
    Y = secD Y w * (secC Y w*(secD Y w+C w.x*secC Y w+secU Y w)+secS Y w)+secR Y w := by
  have h₁ := modByMonic_add_div Y (secD Y w)
  have h₂ := modByMonic_add_div (secQuot Y w) (secC Y w)
  change secR Y w + secD Y w * secQuot Y w=Y at h₁
  change secS Y w + secC Y w * secLast Y w=secQuot Y w at h₂
  nth_rw 1 [←h₁]
  rw [←h₂,secU]
  ring

theorem secU_support {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) :
    (secU Y w).natDegree≤4 ∧ (secU Y w).coeff 3=0 := by
  let D:=secD Y w
  let C8:=secC Y w
  let E:=Y-D*D*C8-C w.x*D*C8*C8
  let U:=secU Y w
  have hd:=secD_center hy w
  have hc:=secC_center hy w
  obtain ⟨hE,hE23⟩:=section_factor_residual hy w (sectionT_ok hy w)
  change E.natDegree≤24 at hE
  change E.coeff 23=0 at hE23
  have hDU : U=E /ₘ D /ₘ C8 := by
    have hY : E = Y-D*(C8*(D+C w.x*C8)) := by unfold E;ring
    rw [hY,sub_divByMonic,mul_divByMonic_cancel_left _ hd.monic,sub_divByMonic,mul_divByMonic_cancel_left _ hc.monic]
    change (secLast Y w - D - C w.x*C8) = secLast Y w - (D+C w.x*C8)
    ring
  have hU : U.natDegree≤4 := by
    rw [hDU,natDegree_divByMonic _ hc.monic,natDegree_divByMonic _ hd.monic,hc.degree,hd.degree]
    omega
  have hS:=secS_bound hy w
  have hR:=secR_bound hy w
  have hDC:=hd.mul hc
  have hr : E = (D*C8)*U+D*secS Y w+secR Y w := by
    unfold E
    nth_rw 1 [sec_raw_decompose Y w]
    ring
  have hDS : (D*secS Y w).natDegree≤19 := natDegree_mul_le.trans (by rw [hd.degree];omega)
  have h := congrArg (fun p:R[X]=>p.coeff 23) hr
  rw [hE23,coeff_add,coeff_add,coeff_eq_zero_above hDS (by decide),coeff_eq_zero_of_natDegree_lt (hR.trans (by decide)),
    add_zero,add_zero,show (23:ℕ)=20+4-1 by decide,coeff_mul_next_bound hDC.degree.le hU (by decide) (by decide),
    hDC.top,hDC.prev (by decide),one_mul,zero_mul,add_zero] at h
  exact ⟨hU,h.symm⟩

def spillS (p : R[X]) : R[X] :=
  C (p.coeff 7)*X^7+C (p.coeff 6)*X^6+C (p.coeff 5)*X^5+C (p.coeff 3)*X^3

def spillR (p : R[X]) : R[X] :=
  C (p.coeff 11)*X^11+C (p.coeff 10)*X^10+C (p.coeff 9)*X^9+C (p.coeff 7)*X^7+
    C (p.coeff 6)*X^6+C (p.coeff 5)*X^5+C (p.coeff 3)*X^3

def secTerm (Y : R[X]) (w : RowInput R) := secS Y w - spillS (secS Y w)
def secLow (Y : R[X]) (w : RowInput R) := secRsub Y w - spillR (secRsub Y w)

def lowSpace (p : R[X]) : Prop := p.natDegree≤4 ∧ p.coeff 3=0

lemma secTerm_low {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) : lowSpace (secTerm Y w) := by
  have hS:=secS_bound hy w
  have hb : (spillS (secS Y w)).natDegree≤7 := by unfold spillS;compute_degree!
  have hdiff:=bound_sub_same (Nat.le_of_lt_succ hS) hb
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    by_cases h : j≤7
    · interval_cases j <;> simp [secTerm,spillS,coeff_C_mul,coeff_X_pow]
    · exact coeff_eq_zero_above hdiff (by omega)
  · simp [secTerm,spillS,coeff_C_mul,coeff_X_pow]

lemma secLow_low {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) : lowSpace (secLow Y w) := by
  have hR:=secR_bound hy w
  have hC:=secC_center hy w
  have hRC : (secRsub Y w).natDegree≤11 := bound_sub_same (Nat.le_of_lt_succ hR) ((natDegree_C_mul_le ..).trans (hC.degree.le.trans (by decide)))
  have hr8 : (secRsub Y w).coeff 8=0 := by
    unfold secRsub secBeta
    rw [coeff_sub,coeff_C_mul,hC.top];ring
  have hb : (spillR (secRsub Y w)).natDegree≤11 := by unfold spillR;compute_degree!
  have hdiff:=bound_sub_same hRC hb
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    by_cases h : j≤11
    · interval_cases j <;> simp [secLow,spillR,coeff_C_mul,coeff_X_pow,hr8]
    · exact coeff_eq_zero_above hdiff (by omega)
  · simp [secLow,spillR,coeff_C_mul,coeff_X_pow]

/-- Original eleven coefficients, with the same ordered four quotient
remainder and seven projected first remainder slots. -/
def rows (Y : R[X]) (w : RowInput R) : Fin 11→R :=
  ![(secS Y w).coeff 7,(secS Y w).coeff 6,(secS Y w).coeff 5,(secS Y w).coeff 3,
    (secRsub Y w).coeff 11,(secRsub Y w).coeff 10,(secRsub Y w).coeff 9,
    (secRsub Y w).coeff 7,(secRsub Y w).coeff 6,(secRsub Y w).coeff 5,(secRsub Y w).coeff 3]

omit [Nontrivial R] in
theorem spill_identity (Y : R[X]) (w : RowInput R) :
    Y - (secD Y w * (secC Y w*(secD Y w+C w.x*secC Y w+secU Y w)+secTerm Y w) +
       C (secBeta Y w)*secC Y w+secLow Y w) =
    secD Y w*spillS (secS Y w)+spillR (secRsub Y w) := by
  nth_rw 1 [sec_raw_decompose Y w]
  unfold secTerm secLow secRsub
  ring

#print axioms secU_support
#print axioms secTerm_low
#print axioms secLow_low
#print axioms spill_identity
end
end MultiplicationBudget.BRowBridge
