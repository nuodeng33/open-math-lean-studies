import BRowScheme
import Mathlib.Tactic.FinCases
import SixthPacketCenter
import SixthReciprocalTruncation

/-! Recover the eighth-degree constant directly from the original two
monic divisions. Only the sixth remainder has to be nonzero. No assumption
on the valuation or integrality of the recovered coefficient is imposed. -/
namespace MF25.ReflectionSixthPacket.Constant
open Polynomial MultiplicationBudget MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 25000
variable {K : Type} [Field K] [CharZero K]

def seed (w : RowInput K) : RowInput K := {w with u:=0}
def defect (Y : K[X]) (w : RowInput K) :=
  secLast Y (seed w) - (secW Y w + 2*C w.x)*secC Y w

theorem changed_factor (Y : K[X]) (w : RowInput K) :
    secC Y (seed w) = secC Y w + C w.u := by
  change cFactor (secV Y w) (secW Y w) w.x 0 =
    cFactor (secV Y w) (secW Y w) w.x w.u + C w.u
  unfold cFactor lowCorr
  rw [map_zero]
  ring

theorem defect_formula (Y : K[X]) (w : RowInput K) :
    let T := sectionT Y w
    let V := secV Y w
    let W := secW Y w
    defect Y w-lOf Y T =
      (secD Y w-T) + secU Y (seed w) - C w.x*(V-W*wbar V W) +
        C w.x*lowCorr V W w.x 0 + C w.u*(W+2*C w.x) := by
  let T := sectionT Y w
  let V := secV Y w
  let W := secW Y w
  have id : lOf Y T+V*W=T := modByMonic_add_div T V
  have eq : secU Y (seed w)=secLast Y (seed w)-secD Y w-C w.x*secC Y (seed w) := rfl
  have e₀ : secC Y (seed w)=V-(C w.x*wbar V W+C 0) := rfl
  have e : secC Y w=V-(C w.x*wbar V W+C w.u) := rfl
  dsimp only
  change secLast Y (seed w)-(W+2*C w.x)*secC Y w-lOf Y T =
    (secD Y w-T)+secU Y (seed w)-C w.x*(V-W*wbar V W)+
      C w.x*lowCorr V W w.x 0+C w.u*(W+2*C w.x)
  rw [eq,e₀,e,lowCorr,map_zero]
  linear_combination -id

theorem defect_low {Y : K[X]} (hy : Centered Y 32) (w : RowInput K) :
    let L := lOf Y (sectionT Y w)
    (defect Y w-L).natDegree ≤ 4 ∧
    (defect Y w-L).coeff 3 = -w.x*hOf Y (sectionT Y w) := by
  let T := sectionT Y w
  let V := secV Y w
  let W := secW Y w
  have ht : Centered T 12 := section_center _ _
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hd : (secD Y w-T).natDegree ≤ 4 := dFactor_delta_bound hw _ _ _ _
  have hd' : (secD Y w-T).coeff 3 = 0 := dFactor_delta_prev hw _ _ _ _
  have hU := secU_support hy (seed w)
  obtain ⟨hm,hm'⟩ := wbar_mul_slots hv hw
  have hp : (W+2*C w.x).natDegree ≤ 4 := bound_add_same hw.degree.le (by compute_degree!)
  have hp' : (W+2*C w.x).coeff 3 = 0 := by
    rw [coeff_add,hw.prev (by decide : 0<4),zero_add,← C_ofNat,← C_mul]
    simp
  change (defect Y w-lOf Y T).natDegree ≤ 4 ∧
    (defect Y w-lOf Y T).coeff 3 = -w.x*hOf Y T
  have diff : defect Y w-lOf Y T = (secD Y w-T) + secU Y (seed w) - C w.x*(V-W*wbar V W) +
        C w.x*lowCorr V W w.x 0 + C w.u*(W+2*C w.x) := defect_formula Y w
  rw [diff]
  constructor
  · exact bound_add_same (bound_add_same
      (bound_sub_same (bound_add_same hd hU.1) ((natDegree_C_mul_le ..).trans hm))
      ((natDegree_C_mul_le ..).trans (lowCorr_bound _ _ _ _))) ((natDegree_C_mul_le ..).trans hp)
  · simp only [coeff_add,coeff_sub,coeff_C_mul,hd',hU.2,hm',lowCorr_prev,hp']
    change 0+0-w.x*hOf Y T+w.x*0+w.u*0 = _
    ring

theorem sixth_change {Y : K[X]} (hy : Centered Y 32) (w : RowInput K) :
    secS Y w = secS Y (seed w) + C w.u*defect Y w := by
  have hc := secC_center hy w
  have L := l_bound hy (section_center Y w)
  have d : (defect Y w).natDegree ≤ 7 := by
    have diff := (defect_low hy w).1
    rw [← sub_add_cancel (defect Y w) (lOf Y (sectionT Y w))]
    exact bound_add_same (diff.trans (by decide)) (Nat.le_of_lt_succ L)
  have small : (secS Y (seed w)+C w.u*defect Y w).natDegree ≤ 7 := bound_add_same
    (Nat.le_of_lt_succ (secS_bound hy _)) ((natDegree_C_mul_le ..).trans d)
  have high : secS Y (seed w)+secC Y (seed w)*secLast Y (seed w)=secQuot Y w :=
    modByMonic_add_div (secQuot Y (seed w)) (secC Y (seed w))
  rw [changed_factor] at high
  refine (modByMonic_eq_of_dvd_sub hc.monic ?_).trans
    ((modByMonic_eq_self_iff hc.monic).2 (degree_lt_of_bound small hc.monic hc.degree (by decide)))
  refine ⟨secLast Y (seed w) + C w.u*(secW Y w + 2*C w.x),?_⟩
  rw [← high,defect]
  ring

def slope3 (Y : K[X]) (w : RowInput K) :=
  (lOf Y (sectionT Y w)).coeff 3-w.x*hOf Y (sectionT Y w)

theorem quotient_slots {Y : K[X]} (hy : Centered Y 32) (w : RowInput K) :
    let s := secS Y w
    let z := secS Y (seed w)
    s.coeff 7 = z.coeff 7 ∧
    s.coeff 6 = z.coeff 6 + w.u*w.f ∧
    s.coeff 5 = z.coeff 5 + w.u*w.g ∧
    s.coeff 3 = z.coeff 3 + w.u*slope3 Y w := by
  obtain ⟨h7,h6,h5,_⟩ := sectionT_rows hy w
  obtain ⟨low,h3⟩ := defect_low hy w
  have top (j : ℕ) (h : 4<j) :
      (defect Y w).coeff j=(lOf Y (sectionT Y w)).coeff j := by
    have tmp := coeff_eq_zero_above low h
    rwa [coeff_sub,sub_eq_zero] at tmp
  have h3' : (defect Y w).coeff 3=slope3 Y w := by
    rw [coeff_sub] at h3
    unfold slope3
    rw [sub_eq_iff_eq_add.mp h3]
    ring
  dsimp only
  rw [sixth_change hy w]
  simp only [coeff_add,coeff_C_mul,top 7 (by decide),top 6 (by decide),top 5 (by decide),
    h7,h6,h5,h3',mul_zero,add_zero,and_self]

theorem projected_slots (Y : K[X]) (w : RowInput K) (j : ℕ) (hj : j ≠ 0) :
    (secRsub Y w).coeff j=(secRsub Y (seed w)).coeff j := by
  have same : secR Y (seed w)=secR Y w := rfl
  have beta : secBeta Y (seed w)=secBeta Y w := rfl
  rw [secRsub,secRsub,same,beta,changed_factor,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,
    coeff_add,coeff_C,ite_eq_right hj,add_zero]

def read (Y : K[X]) (w : RowInput K) := -(secS Y (seed w)).coeff 6 / w.f

/-- Three quotients at zero constant plus seven projected rows. -/
def reduced (Y : K[X]) (w : RowInput K) :=
  let z := secS Y (seed w)
  z.coeff 7=0 ∧ w.f*z.coeff 5-w.g*z.coeff 6=0 ∧
  w.f*z.coeff 3-slope3 Y w*z.coeff 6=0 ∧
  ∀ j : Fin 11, 4 ≤ j.val → rows Y (seed w) j=0

theorem elimination {Y : K[X]} (hy : Centered Y 32) (w : RowInput K) (hf : w.f ≠ 0) :
    rows Y w=0 ↔ w.u=read Y w ∧ reduced Y w := by
  obtain ⟨h7,h6,h5,h3⟩ := quotient_slots hy w
  have pro (j : Fin 11) (hj : 4 ≤ j.val) : rows Y w j=rows Y (seed w) j := by
    fin_cases j
    · change 4≤0 at hj;omega
    · change 4≤1 at hj;omega
    · change 4≤2 at hj;omega
    · change 4≤3 at hj;omega
    · exact projected_slots Y w 11 (by decide)
    · exact projected_slots Y w 10 (by decide)
    · exact projected_slots Y w 9 (by decide)
    · exact projected_slots Y w 7 (by decide)
    · exact projected_slots Y w 6 (by decide)
    · exact projected_slots Y w 5 (by decide)
    · exact projected_slots Y w 3 (by decide)
  have pivot : (secS Y w).coeff 6=0 ↔ w.u=read Y w := by
    rw [h6,read,eq_div_iff hf]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro eq
    have se : (secS Y w).coeff 6=0 := congrFun eq 1
    have sf : (secS Y w).coeff 5=0 := congrFun eq 2
    have st : (secS Y w).coeff 3=0 := congrFun eq 3
    refine ⟨pivot.mp se,h7.symm.trans (congrFun eq 0),?_,?_,fun j hj =>
      (pro j hj).symm.trans (congrFun eq j)⟩
    · rw [h6] at se
      rw [h5] at sf
      linear_combination w.f*sf-w.g*se
    · rw [h6] at se
      rw [h3] at st
      linear_combination w.f*st-slope3 Y w*se
  · rintro ⟨u,seven,five,three,rest⟩
    have se := pivot.mpr u
    have sf : (secS Y w).coeff 5 = 0 := by
      apply (mul_eq_zero.mp (show w.f*(secS Y w).coeff 5=0 from by
        rw [h6] at se
        rw [h5]
        linear_combination five+w.g*se)).resolve_left hf
    have st : (secS Y w).coeff 3 = 0 := by
      apply (mul_eq_zero.mp (show w.f*(secS Y w).coeff 3=0 from by
        rw [h6] at se
        rw [h3]
        linear_combination three+slope3 Y w*se)).resolve_left hf
    funext j
    change rows Y w j=0
    by_cases hj : 4 ≤ j.val
    · exact (pro j hj).trans (rest j hj)
    have j4 : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases j4 with rfl|rfl|rfl|rfl
    · exact h7.trans seven
    · exact se
    · exact sf
    · exact st

#print axioms defect_low
#print axioms sixth_change
#print axioms quotient_slots
#print axioms projected_slots
#print axioms elimination
end
end MF25.ReflectionSixthPacket.Constant

/-! The constant of the degree-eight factor is a Laurent readout. The
series column stores e³u. Decode only on the punctured chart, with the
original open conditions on e and Z left visible. -/
namespace MF25.ReflectionSixthPacket.Chart
open Polynomial MultiplicationBudget MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 23000
variable {E Γ : Type} [Field E] [CharZero E] [LinearOrderedCommGroupWithZero Γ]

def decode (a : Normal E) := {a with u:=a.u/a.e^3}
def encode (a : Normal E) := {a with u:=a.e^3*a.u}

omit [CharZero E] in
theorem decode_encode {a : Normal E} (he : a.e≠0) : decode (encode a)=a := by
  ext
  all_goals first | rfl | exact mul_div_cancel_left₀ _ (pow_ne_zero 3 he)

omit [CharZero E] in
theorem encode_decode {a : Normal E} (he : a.e≠0) : encode (decode a)=a := by
  ext
  all_goals first | rfl | exact mul_div_cancel₀ _ (pow_ne_zero 3 he)

omit [CharZero E] in
theorem decode_center (ν : Valuation E Γ) (Z : E) (a : Normal E) :
    center ν Z (decode a) ↔ center ν Z a := Iff.rfl

omit [CharZero E] in
theorem decode_rel (h Z : E) (a : Normal E) :
    Rel h Z (decode a) ↔ Rel h Z a := Iff.rfl

/-- Read all quotient and projection equations at zero octic constant.
The only appearance of the stored constant is the final scalar equation. -/
def ClearedRows (Y : E[X]) (h Z : E) (a : Normal E) :=
  let x := recover h Z a
  let w := rawRows x
  Constant.reduced Y w ∧
    (pOf Y (sectionT Y w)).coeff 11 = x.P ∧
    a.u = a.e^3 * Z^4 * Constant.read Y w

theorem genuine_decode {Y : E[X]} (hy : Centered Y 32) (h Z : E) (a : Normal E)
    (hZ : Z≠0) (he : a.e≠0) :
    Genuine Y (recover h Z (decode a)) ↔ ClearedRows Y h Z a := by
  let x := recover h Z a
  let w := rawRows x
  let w' := rawRows (recover h Z (decode a))
  have nz : w'.f≠0 := inv_ne_zero (pow_ne_zero 3 hZ)
  have coeff : w'.u=Constant.read Y w' ↔ a.u=a.e^3 * Z^4 * Constant.read Y w := by
    change a.u/a.e^3/Z^4=Constant.read Y w ↔ _
    rw [div_div,div_eq_iff (mul_ne_zero (pow_ne_zero 3 he) (pow_ne_zero 4 hZ)),
      mul_comm (Constant.read Y w)]
  rw [genuine_iff,Constant.elimination hy w' nz,coeff]
  change ((_ ∧ Constant.reduced Y w) ∧ (pOf Y (sectionT Y w)).coeff 11=x.P) ↔ _
  exact ⟨fun a => ⟨a.1.2,a.2,a.1.1⟩,fun a => ⟨⟨a.2.2,a.1⟩,a.2.1⟩⟩

theorem genuine_encode {Y : E[X]} (hy : Centered Y 32) (h Z : E) (a : Normal E)
    (hZ : Z≠0) (he : a.e≠0) :
    Genuine Y (recover h Z a) ↔ ClearedRows Y h Z (encode a) := by
  rw [←genuine_decode hy h Z (encode a) hZ he,decode_encode he]

theorem recovered_unique {Y : E[X]} (hy : Centered Y 32) (h Z : E)
    {a b : Normal E} (hZ : Z≠0) (he : a.e≠0) (hb : b.e≠0)
    (same : {a with u:=0}={b with u:=0})
    (ha : Genuine Y (recover h Z a)) (hg : Genuine Y (recover h Z b)) : a=b := by
  have h₁ := ((genuine_encode hy h Z a hZ he).mp ha).2.2
  have h₂ := ((genuine_encode hy h Z b hZ hb).mp hg).2.2
  let r := fun t : Normal E => t.e^3 * Z^4 * Constant.read Y (rawRows (recover h Z t))
  have eq := congrArg r same
  change r (encode a)=r (encode b) at eq
  have eu : a.e^3*a.u=b.e^3*b.u := h₁.trans (eq.trans h₂.symm)
  have hne := congrArg Normal.e same
  change a.e=b.e at hne
  rw [←hne] at eu
  have u := mul_left_cancel₀ (pow_ne_zero 3 he) eu
  have hh := congrArg (fun t : Normal E => {t with u:=a.u}) same
  exact hh.trans (show {b with u:=a.u}=b from by rw [u])

#print axioms decode_encode
#print axioms encode_decode
#print axioms genuine_decode
#print axioms genuine_encode
#print axioms recovered_unique
end
end MF25.ReflectionSixthPacket.Chart

/-! Exact reduction of S₇ to the two numerator terms on the real
ordered equations. The seventh coefficient is unchanged by the free
constant, and the prefix identity cancels the apparent square in α. -/
namespace MF25.ReflectionSixthPacket.Constant
open Polynomial MultiplicationBudget MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 25000
variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
private theorem seven_mod {d p : K[X]} (hd : Centered d 8) (hp : p.natDegree ≤ 11) :
    (p %ₘ d).coeff 7 =
    p.coeff 7-p.coeff 11*d.coeff 4-p.coeff 10*d.coeff 5-
      (p.coeff 9-p.coeff 11*d.coeff 6)*d.coeff 6 := by
  let A := p.coeff 11
  let B := p.coeff 10
  let H := p.coeff 9-A*d.coeff 6
  let J := p.coeff 8-A*d.coeff 5-B*d.coeff 6
  let q := C A*(d*X^3) + C B*(d*X^2) + C H*(d*X) + C J*d
  have top : d.coeff 8=1 := hd.top
  have below : d.coeff 7=0 := hd.prev (by decide : 0<8)
  have vanish (i : ℕ) (hi : 8 < i) : d.coeff i=0 :=
    coeff_eq_zero_of_natDegree_lt (hd.degree.trans_lt hi)
  have deg : q.natDegree ≤ 11 := by
    have g (k : ℕ) (hk : k≤3) : (d*X^k).natDegree ≤ 11 :=
      natDegree_mul_le.trans (by rw [hd.degree,natDegree_X_pow];omega)
    have h : (d*X).natDegree ≤ 11 := by simpa only [pow_one] using g 1 (by decide)
    exact bound_add_same (bound_add_same (bound_add_same
      ((natDegree_C_mul_le ..).trans (g 3 (by decide)))
      ((natDegree_C_mul_le ..).trans (g 2 (by decide))))
      ((natDegree_C_mul_le ..).trans h))
      ((natDegree_C_mul_le ..).trans (hd.degree.le.trans (by decide)))
  have small : (p-q).natDegree ≤ 7 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases high : j≤11
    · interval_cases j <;> simp only [q,coeff_sub,coeff_add,coeff_C_mul] <;>
        norm_num [coeff_mul_X_pow',top,below,
        vanish 9 (by decide),vanish 10 (by decide),vanish 11 (by decide),J,H,A,B]
    · exact coeff_eq_zero_of_natDegree_lt ((bound_sub_same hp deg).trans_lt (by omega))
  have congr : p %ₘ d = (p-q) %ₘ d := by
    apply modByMonic_eq_of_dvd_sub hd.monic
    use C A*X^3+C B*X^2+C H*X+C J
    unfold q
    ring
  rw [congr,(modByMonic_eq_self_iff hd.monic).mpr
    (degree_lt_of_bound small hd.monic hd.degree (by decide))]
  simp only [q,coeff_sub,coeff_add,coeff_C_mul]
  norm_num [coeff_mul_X_pow',below,A,B,H]
  ring

private theorem quotient_small {Y : K[X]} (hy : Centered Y 32) (w : RowInput K) :
    let T := sectionT Y w
    let Δ := secD Y w-T
    ∃ B : K[X], B.natDegree≤4 ∧
      secQuot Y w=(T-Δ)*secV Y w+pOf Y T+B := by
  let T := sectionT Y w
  let D := secD Y w
  let Δ := D-T
  let V := secV Y w
  let P := pOf Y T
  have ht : Centered T 12 := section_center _ _
  have hd : Centered D 12 := secD_center hy _
  have hΔ : Δ.natDegree ≤ 4 := dFactor_delta_bound (w_top hy ht) _ _ _ _
  have hv : V.natDegree ≤ 8 := (v_top hy ht).degree.le
  have hp : P.natDegree ≤ 11 := Nat.le_of_lt_succ (p_bound ht)
  have hR : (Y %ₘ T).natDegree ≤ 11 :=
    Nat.le_of_lt_succ (rem_bound ht.monic ht.degree (by decide))
  have h1 : Y %ₘ T + T*(Y /ₘ T) = Y := modByMonic_add_div _ _
  have h2 : P+T*V=Y /ₘ T := modByMonic_add_div _ _
  have id : Y-D*((T-Δ)*V+P)=Y %ₘ T+Δ*Δ*V-Δ*P := by
    rw [h2.symm] at h1
    unfold Δ
    linear_combination -h1
  have cap : (Y-D*((T-Δ)*V+P)).natDegree ≤ 16 := by
    rw [id]
    exact bound_sub_same (bound_add_same (hR.trans (by decide))
      (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add hΔ hΔ)) hv)))
      (natDegree_mul_le.trans ((add_le_add hΔ hp).trans (by decide)))
  refine ⟨(Y-D*((T-Δ)*V+P)) /ₘ D,?_,?_⟩
  · rw [natDegree_divByMonic _ hd.monic,hd.degree]
    omega
  · rw [sub_divByMonic,mul_divByMonic_cancel_left _ hd.monic]
    change Y /ₘ D = (T-Δ)*V+P+(Y /ₘ D-((T-Δ)*V+P))
    ring

omit [CharZero K] in
private theorem multiply_slots (V W q : K[X]) (h : q.natDegree ≤ 6) :
    let B := wbar V W*q
    B.coeff 10=q.coeff 6 ∧ B.coeff 9=q.coeff 5 ∧
    B.coeff 7=q.coeff 3+(V.coeff 6-W.coeff 2)*q.coeff 5+(V.coeff 5-W.coeff 1)*q.coeff 6 := by
  have high (i : ℕ) (hi : 6 < i) : q.coeff i=0 := coeff_eq_zero_above h hi
  dsimp only [wbar]
  simp only [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',coeff_X_mul]
  norm_num [high 7 (by decide),high 8 (by decide),high 9 (by decide)]

def J (Y : K[X]) (w : RowInput K) :=
  (lOf Y (sectionT Y w)).coeff 3 - (secW Y w).coeff 2*w.g - (secW Y w).coeff 1*w.f

def N (Y : K[X]) (w : RowInput K) :=
  (secV Y w).coeff 4*(pOf Y (sectionT Y w)).coeff 11-(pOf Y (sectionT Y w)).coeff 7

theorem seventh_identity {Y : K[X]} (hy : Centered Y 32) (w : RowInput K) :
    (secS Y w).coeff 7 = w.x*J Y w-N Y w := by
  let T := sectionT Y w
  let V := secV Y w
  let W := secW Y w
  let L := lOf Y T
  let U := wbar V W
  let P := pOf Y T
  let Δ := secD Y w-T
  let E := V-W*U
  let M := L-Δ-C w.x*E+C w.x^2*U
  let D := secC Y (seed w)
  have ht : Centered T 12 := section_center _ _
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hd : Centered D 8 := secC_center hy _
  have hu : Centered U 4 := wbar_top V W
  have hδ : Δ.natDegree≤4 := dFactor_delta_bound hw _ _ _ _
  have hδ3 : Δ.coeff 3=0 := dFactor_delta_prev hw _ _ _ _
  obtain ⟨hL7,hL6,hL5,hP,hP10,hP9⟩ := sectionT_rows hy w
  have hE : E.natDegree≤4 ∧ E.coeff 3=hOf Y T := wbar_mul_slots hv hw
  have hL : L.natDegree≤6 := by
    have bound : L.natDegree<8 := l_bound hy ht
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases j : i=7
    · rw [j];exact hL7
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have delta : (M-L).natDegree ≤ 4 ∧ (M-L).coeff 3 = -w.x*hOf Y T := by
    have e : M-L= C (w.x^2)*U - Δ-C w.x*E := by unfold M;rw [map_pow];ring
    rw [e]
    refine ⟨bound_sub_same (bound_sub_same ((natDegree_C_mul_le ..).trans hu.degree.le)
      hδ) ((natDegree_C_mul_le ..).trans hE.1),?_⟩
    rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,hδ3,hE.2,hu.prev (by decide : 0<4)]
    ring
  have hM : M.natDegree≤6 := by
    rw [←sub_add_cancel M L]
    exact bound_add_same (delta.1.trans (by decide)) hL
  have eq5 : M.coeff 5=w.g := by
    have e := coeff_eq_zero_above delta.1 (by decide : 4<5)
    rw [coeff_sub,sub_eq_zero] at e
    exact e.trans hL5
  have eq6 : M.coeff 6=w.f := by
    have e := coeff_eq_zero_above delta.1 (by decide : 4<6)
    rw [coeff_sub,sub_eq_zero] at e
    exact e.trans hL6
  have eq3 : M.coeff 3=L.coeff 3-w.x*hOf Y T := by
    have e := delta.2
    rw [coeff_sub] at e
    linear_combination e
  have eD : D=V-C w.x*U := by
    change V-(C w.x*U+C 0)=_
    rw [map_zero,add_zero]
  have Ldef : L+V*W=T := modByMonic_add_div T V
  have id : T-Δ=(W+C w.x)*D+M := by
    rw [eD]
    unfold M E
    linear_combination -Ldef
  obtain ⟨B,hB,hq⟩ := quotient_small hy w
  let A := P+B+C w.x*(U*M)
  have rem : secS Y (seed w)=A %ₘ D := by
    change secQuot Y w %ₘ D=_
    apply modByMonic_eq_of_dvd_sub hd.monic
    use T-Δ+C w.x*U*(W+C w.x)
    change secQuot Y w = (T-Δ)*V+P+B at hq
    rw [hq]
    unfold A
    linear_combination -(T-Δ)*eD + C w.x*U*id
  have q10 : (U*M).natDegree ≤ 10 := natDegree_mul_le.trans (add_le_add hu.degree.le hM)
  have hA : A.natDegree≤11 := bound_add_same
    (bound_add_same (Nat.le_of_lt_succ (p_bound ht)) (hB.trans (by decide)))
    ((natDegree_C_mul_le ..).trans (q10.trans (by decide)))

  have D4 : D.coeff 4=V.coeff 4-w.x := by
    rw [eD,coeff_sub,coeff_C_mul,hu.top,mul_one]
  have D5 : D.coeff 5=V.coeff 5 := cFactor_high w.x 0 (by decide)
  have D6 : D.coeff 6=V.coeff 6 := cFactor_high w.x 0 (by decide)
  obtain ⟨m10,m9,m7⟩ := multiply_slots V W M hM
  have s10 : (U*M).coeff 10=w.f := m10.trans eq6
  have s9 : (U*M).coeff 9=w.g := m9.trans eq5
  have s7 : (U*M).coeff 7=L.coeff 3-w.x*hOf Y T+
      (V.coeff 6-W.coeff 2)*w.g+(V.coeff 5-W.coeff 1)*w.f := by
    rw [←eq3,←eq5,←eq6]
    exact m7
  have A10 : A.coeff 10=w.x*w.f := by
    have p10 : P.coeff 10=0 := hP10
    rw [show A=P+B+C w.x*(U*M) from rfl,coeff_add,coeff_add,coeff_C_mul,s10,p10,
      coeff_eq_zero_above hB (by decide : 4<10),zero_add,zero_add]
  have A9 : A.coeff 9=V.coeff 6*w.x*hOf Y T+w.x*w.g := by
    have p9 : P.coeff 9=V.coeff 6*w.x*hOf Y T := hP9
    rw [show A=P+B+C w.x*(U*M) from rfl,coeff_add,coeff_add,coeff_C_mul,s9,p9,
      coeff_eq_zero_above hB (by decide : 4<9),add_zero]
  have A11 : A.coeff 11=P.coeff 11 := by
    rw [show A=P+B+C w.x*(U*M) from rfl,coeff_add,coeff_add,coeff_C_mul,
      coeff_eq_zero_above hB (by decide : 4<11),coeff_eq_zero_above q10 (by decide),
      mul_zero,add_zero,add_zero]
  have A7 : A.coeff 7=P.coeff 7+w.x*(U*M).coeff 7 := by
    rw [show A=P+B+C w.x*(U*M) from rfl,coeff_add,coeff_add,coeff_C_mul,
      coeff_eq_zero_above hB (by decide : 4<7),add_zero]
  have p11 : P.coeff 11=w.x*hOf Y T := hP
  rw [(quotient_slots hy w).1,rem,seven_mod hd hA,D4,D5,D6,A10,A9,A11,A7,s7]
  change _=w.x*(L.coeff 3-W.coeff 2*w.g-W.coeff 1*w.f)-
    (V.coeff 4*P.coeff 11-P.coeff 7)
  rw [p11]
  ring

theorem seventh_cleared {Y : K[X]} (hy : Centered Y 32) (w : RowInput K)
    {e : K} (he : e*w.x=1) :
    (secS Y w).coeff 7=0 ↔ J Y w-e*N Y w=0 := by
  have nz : e≠0 := left_ne_zero_of_mul_eq_one he
  rw [←mul_eq_zero_iff_left nz,seventh_identity hy w,mul_sub,←mul_assoc,he,one_mul]

#print axioms seventh_identity
#print axioms seventh_cleared
end
end MF25.ReflectionSixthPacket.Constant

/-! The reciprocal-parameter form of the actual equations, before either
weighted substitution. All reductions are equivalences off the excluded
denominators. In particular the cleared constant is read back with the
correct power of the original base Z. -/
namespace MF25.ReflectionSixthPacket.Constant
open Polynomial MultiplicationBudget MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
variable {K : Type} [Field K] [CharZero K]

def reciprocal (Y : K[X]) (w : RowInput K) (e : K) (j : ℕ) :=
  let Q := secQuot Y w
  let V := secV Y w
  let U := wbar V (secW Y w)
  e^3*(shiftR0 Q V).coeff j+e^2*(shiftR1 Q V U).coeff j+
    e*(shiftR2 Q V U).coeff j+(shiftR3 Q V U).coeff j

theorem reciprocal_eq {Y : K[X]} (hy : Centered Y 32) (w : RowInput K)
    {e : K} (he : e*w.x=1) (j : ℕ) (hj : 4 < j ∨ j=3) :
    reciprocal Y w e j=e^3*(secS Y (seed w)).coeff j := by
  let Q := secQuot Y w
  let V := secV Y w
  let U := wbar V (secW Y w)
  have hq : Q.natDegree≤20 := by
    have hd := secD_center hy w
    unfold Q secQuot
    rw [natDegree_divByMonic _ hd.monic,hy.degree,hd.degree]
  have hv : Centered V 8 := v_top hy (section_center Y w)
  have hu : Centered U 4 := wbar_top _ _
  have hc : secC Y (seed w) = V-C w.x*U := by
    change V-(C w.x*U+C 0)=_
    rw [map_zero,add_zero]
  have ne := left_ne_zero_of_mul_eq_one he
  have inv : w.x=e⁻¹ := by
    apply mul_left_cancel₀ ne
    rw [he,mul_inv_cancel₀ ne]
  rw [secS,hc,show secQuot Y (seed w)=Q from rfl,variable_octic_high hq hv hu w.x j hj]
  change e^3*(shiftR0 Q V).coeff j+e^2*(shiftR1 Q V U).coeff j+
    e*(shiftR2 Q V U).coeff j+(shiftR3 Q V U).coeff j=_
  rw [inv]
  field_simp

def remaining (Y : K[X]) (w : RowInput K) (e : K) :=
  J Y w-e*N Y w=0 ∧
  w.f*reciprocal Y w e 5-w.g*reciprocal Y w e 6=0 ∧
  w.f*reciprocal Y w e 3-slope3 Y w*reciprocal Y w e 6=0 ∧
  ∀ j : Fin 11, 4 ≤ j.val → rows Y (seed w) j=0

theorem remaining_iff {Y : K[X]} (hy : Centered Y 32) (w : RowInput K)
    {e : K} (he : e*w.x=1) : remaining Y w e ↔ reduced Y w := by
  have nz := pow_ne_zero 3 (left_ne_zero_of_mul_eq_one he)
  have key (f g u v : K) : f*(e^3*u)-g*(e^3*v)=0 ↔ f*u-g*v=0 := by
    rw [show f*(e^3*u)-g*(e^3*v)=e^3*(f*u-g*v) by ring,mul_eq_zero_iff_left nz]
  rw [remaining,reciprocal_eq hy w he 5 (by decide),reciprocal_eq hy w he 6 (by decide),
    reciprocal_eq hy w he 3 (by decide),key,key,←seventh_cleared hy w he,
    (quotient_slots hy w).1]
  rfl

def eleven (Y : K[X]) (w : RowInput K) (e P : K) :=
  hOf Y (sectionT Y w)-e*P=0 ∧ remaining Y w e

theorem original_iff {Y : K[X]} (hy : Centered Y 32) (x : Chart.Raw K)
    (hf : x.F≠0) {e : K} (he : e*x.alpha=1) :
    Chart.Genuine Y x ↔
      eleven Y (Chart.rawRows x) e x.P ∧ x.u*x.F*e^3= -reciprocal Y (Chart.rawRows x) e 6 := by
  let w := Chart.rawRows x
  have hx : e*w.x=1 := he
  have ne := pow_ne_zero 3 (left_ne_zero_of_mul_eq_one he)
  have pref : (pOf Y (sectionT Y w)).coeff 11=x.P ↔ hOf Y (sectionT Y w)-e*x.P=0 := by
    rw [(sectionT_rows hy w).2.2.2.1,sub_eq_zero]
    constructor
    · intro h
      rw [←h,←mul_assoc,hx,one_mul]
    · intro h
      rw [h,←mul_assoc,mul_comm w.x e,hx,one_mul]
  have last : w.u=read Y w ↔ w.u*w.f*e^3= -reciprocal Y w e 6 := by
    rw [read,eq_div_iff (show w.f≠0 from hf),reciprocal_eq hy w hx 6 (by decide),
      mul_comm (e^3),←neg_mul,mul_left_inj' ne]
  rw [Chart.genuine_iff,elimination hy w hf,eleven,remaining_iff hy w hx,pref,last]
  exact ⟨fun a => ⟨⟨a.2,a.1.2⟩,a.1.1⟩,fun a => ⟨⟨a.2,a.1.2⟩,a.1.1⟩⟩

def rowInput (h Z : K) (a : Chart.Normal K) := Chart.rawRows (Chart.recover h Z a)

def normalizedEleven (Y : K[X]) (h Z : K) (a : Chart.Normal K) :=
  eleven Y (rowInput h Z a) (Z^2*a.e) (Chart.recover h Z a).P

def numerator (Y : K[X]) (h Z : K) (a : Chart.Normal K) :=
  -Z * reciprocal Y (rowInput h Z a) (Z^2*a.e) 6

theorem chart_iff {Y : K[X]} (hy : Centered Y 32) (h Z : K) (a : Chart.Normal K)
    (hZ : Z≠0) (he : a.e≠0) :
    Chart.Genuine Y (Chart.recover h Z (Chart.decode a)) ↔
      normalizedEleven Y h Z a ∧ a.u=numerator Y h Z a := by
  let r := Chart.recover h Z (Chart.decode a)
  have hf : r.F≠0 := inv_ne_zero (pow_ne_zero 3 hZ)
  have hx : (Z^2*a.e)*r.alpha=1 := mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero 2 hZ) he)
  rw [original_iff hy r hf hx]
  change normalizedEleven Y h Z a ∧
      a.u/a.e^3/Z^4*(Z^3)⁻¹*(Z^2*a.e)^3 =
        -reciprocal Y (rowInput h Z a) (Z^2*a.e) 6 ↔ _
  have fac : a.u/a.e^3/Z^4*(Z^3)⁻¹*(Z^2*a.e)^3 = a.u/Z := by
    field_simp
  rw [fac,div_eq_iff hZ,numerator]
  have e (u : K) : -u*Z= -Z*u := by ring
  rw [e]

#print axioms reciprocal_eq
#print axioms remaining_iff
#print axioms original_iff
#print axioms chart_iff
end
end MF25.ReflectionSixthPacket.Constant
