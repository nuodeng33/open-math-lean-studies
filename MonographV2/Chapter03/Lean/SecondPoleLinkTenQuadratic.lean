import SecondPoleLinkTenReadout
import SecondPoleLinkShifted

/-! Exact tagged third coefficient in the original commutative ring. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {R : Type} [CommRing R]

def tenCut (V W Z : R[X]) :=
  8*cut V Z 3-top30 V W*cut V Z 5-top29 V W*cut V Z 6

def tenJ (W P L : R[X]) :=
  2*L.coeff 3+P.coeff 11-2*W.coeff 1*L.coeff 6-2*W.coeff 2*L.coeff 5

def tenAux (P : R[X]) (s r : R) :=
  C (-(s*P.coeff 11))*X-C (r*P.coeff 11)

def tenErr (T V W P L : R[X]) (p s r : R) :=
  let U := shiftPair s r
  0-C 2*(U*L)-U*auxQuot V P 0 0-(W+C p*U)*tenAux P s r+C p*(U*U*V-C (s^2)*T)

def tenBase (V W P L : R[X]) :=
  0-W*L-W*auxQuot V P 0 0

theorem tenSplit (T V W P L : R[X]) (p s r : R) :
    tenCut V W (lowTwo T V W P L (p*s) (p*r))=
      tenCut V W (tenBase V W P L)+p*tenCut V W (tenErr T V W P L p s r) := by
  have h : auxQuot V P (p*s) (p*r)=auxQuot V P 0 0+C p*tenAux P s r := by
    unfold auxQuot tenAux
    simp only [map_add,map_sub,map_neg,map_mul,map_zero]
    ring
  have hb : lowTwo T V W P L (p*s) (p*r)=
      tenBase V W P L+C p*tenErr T V W P L p s r := by
    unfold lowTwo tenBase tenErr
    dsimp only
    rw [shiftPair_mul,h]
    simp only [map_pow,map_mul]
    ring
  rw [hb]
  simp only [tenCut,cut_add,cut_mul]
  ring

variable [Nontrivial R]

omit [Nontrivial R] in
theorem tenDisplacement {V W : R[X]} (hv : Centered V 8) (s r : R) :
    tenCut V W (shiftPair s r*V)=tenR V W*r+tenS V W*s := by
  unfold tenCut cut shiftPair tenR tenS
  simp only [add_mul,mul_assoc,coeff_add,coeff_C_mul]
  have x3 : (X^2*V).coeff 3=V.coeff 1 := by
    rw [show (3:ℕ)=1+2 by decide,coeff_X_pow_mul]
  have x5 : (X^2*V).coeff 5=V.coeff 3 := by
    rw [show (5:ℕ)=3+2 by decide,coeff_X_pow_mul]
  have x6 : (X^2*V).coeff 6=V.coeff 4 := by
    rw [show (6:ℕ)=4+2 by decide,coeff_X_pow_mul]
  have x8 : (X^2*V).coeff 8=V.coeff 6 := by
    rw [show (8:ℕ)=6+2 by decide,coeff_X_pow_mul]
  rw [x3,x5,x6,x8,coeff_X_mul,coeff_X_mul,coeff_X_mul,coeff_X_mul,hv.prev (by decide)]
  ring

theorem corrected_ten {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c p s r : R) (hcp : c*p=t) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let Z := Y%ₘdFactor T W t c (t*(p*s)) (t*(p*r))
    let O := Y%ₘT
    let a := tenA V W
    let b := tenB V W
    let e := P.coeff 11
    tenCut V W Z = tenCut V W O+t*tenCut V W (lowOne T V W P (p*s) (p*r))+
      t^2*(tenCut V W (tenBase V W P L)+p*tenCut V W (tenErr T V W P L p s r))-
      c*tenCut V W P+t^3*(tenTop V W-9*p*(a*r+b*s)-32*p^2*s*r)+
      c*t*(-8*tenJ W P L+16*e-6*(a*L.coeff 5+b*L.coeff 6))+
      2*t^2*(tenR V W*r+tenS V W*s) := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let Z := Y%ₘdFactor T W t c (t*(p*s)) (t*(p*r))
  let U := shiftPair (p*s) (p*r)
  have h1 : U.coeff 1=p*r := by
    unfold U
    rw [shiftPair,coeff_add,coeff_C_mul,coeff_C_mul]
    norm_num [coeff_X_pow,coeff_X]
  have h2 : U.coeff 2=p*s := by
    unfold U
    rw [shiftPair,coeff_add,coeff_C_mul,coeff_C_mul]
    norm_num [coeff_X_pow,coeff_X]
  have h3 := low_mixed_three hy ht hl h10 h9 t c (p*s) (p*r)
  have h5 := low_pair_cut hy ht hl h10 h9 t c (p*s) (p*r) 5 (by decide)
  have h6 := low_pair_cut hy ht hl h10 h9 t c (p*s) (p*r) 6 (by decide)
  have hS := tenSplit T V W P L p s r
  have hR := tenDisplacement (W:=W) (v_top hy ht) (p*s) (p*r)
  have hU : cut V (U*V) 3=p*s*(V.coeff 1-V.coeff 6*V.coeff 3)+p*r*V.coeff 2 := by
    unfold cut U shiftPair
    rw [add_mul,mul_assoc,mul_assoc,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
      coeff_C_mul,coeff_C_mul]
    have x3 : (X^2*V).coeff 3=V.coeff 1 := by
      rw [show (3:ℕ)=1+2 by decide,coeff_X_pow_mul]
    have x8 : (X^2*V).coeff 8=V.coeff 6 := by
      rw [show (8:ℕ)=6+2 by decide,coeff_X_pow_mul]
    rw [x3,x8,coeff_X_mul,coeff_X_mul,(v_top hy ht).prev (by decide)]
    ring
  dsimp only at h3 h5 h6 ⊢
  rw [←hS]
  have hD : 2*t^2*(tenR V W*r+tenS V W*s)=2*c*t*tenCut V W (U*V) := by
    rw [hR]
    linear_combination -2*t*(tenR V W*r+tenS V W*s)*hcp
  rw [hD]
  have h15 : U.coeff (5-4)=p*r := h1
  have h26 : U.coeff (6-4)=p*s := h2
  unfold tenCut
  rw [h3,h5,h6,h15,h26,hU]
  simp only [tenA,tenB,tenTop,tenJ,top30,top29,Nat.reduceSub]
  ring

#print axioms tenCut
#print axioms tenJ
#print axioms tenAux
#print axioms tenErr
#print axioms tenBase
#print axioms tenSplit
#print axioms tenDisplacement
#print axioms corrected_ten

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {R : Type} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
theorem ten_base_exact {V W P L : R[X]} (hw : Centered W 4) (hl : L.natDegree ≤ 6) :
    let a := tenA V W
    let b := tenB V W
    let e := P.coeff 11
    let f := L.coeff 6
    let g := L.coeff 5
    let y := top30 V W
    let w := top29 V W
    tenCut V W (tenBase V W P L) =
      W.coeff 0*(-4*tenJ W P L+12*e-3*(a*g+b*f))-
        3*(a*L.coeff 1+b*L.coeff 2)+
        L.coeff 4*(tenTop V W+3*(a*W.coeff 1+b*W.coeff 2))+
        W.coeff 2*(y*(L.coeff 3-e)+f*(8*V.coeff 3-y*V.coeff 5-w*V.coeff 6))+
        w*W.coeff 1*g := by
  let e := P.coeff 11
  let d := P.coeff 8-V.coeff 5*e
  have hB : tenBase V W P L=0-W*L+C e*(X^3*W)+C d*W := by
    unfold tenBase auxQuot d e
    simp only [zero_mul,neg_zero,add_zero,map_zero,map_neg]
    ring
  have h3 : W.coeff 3=0 := hw.prev (by decide)
  have h5 : W.coeff 5=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have h6 : W.coeff 6=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have h8 : W.coeff 8=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have e3 : (X^3*W).coeff 3=W.coeff 0 := by
    rw [show (3:ℕ)=0+3 by decide,coeff_X_pow_mul]
  have m3 : (W*L).coeff 3=W.coeff 0*L.coeff 3+W.coeff 1*L.coeff 2+W.coeff 2*L.coeff 1 := by
    rw [coeff_window hw.degree.le hl 3 (by decide)]
    change 0+W.coeff 0*L.coeff 3+W.coeff 1*L.coeff 2+W.coeff 2*L.coeff 1+W.coeff 3*L.coeff 0=_
    rw [h3]
    ring
  have e5 : (X^3*W).coeff 5=W.coeff 2 := by
    rw [show (5:ℕ)=2+3 by decide,coeff_X_pow_mul]
  have m5 : (W*L).coeff 5=W.coeff 0*L.coeff 5+W.coeff 1*L.coeff 4+W.coeff 2*L.coeff 3+L.coeff 1 := by
    rw [coeff_window hw.degree.le hl 5 (by decide)]
    change 0+W.coeff 0*L.coeff 5+W.coeff 1*L.coeff 4+W.coeff 2*L.coeff 3+W.coeff 3*L.coeff 2+W.coeff 4*L.coeff 1=_
    rw [h3,hw.top]
    ring
  have e6 : (X^3*W).coeff 6=W.coeff 3 := by
    rw [show (6:ℕ)=3+3 by decide,coeff_X_pow_mul]
  have m6 : (W*L).coeff 6=W.coeff 0*L.coeff 6+W.coeff 1*L.coeff 5+W.coeff 2*L.coeff 4+L.coeff 2 := by
    rw [coeff_window hw.degree.le hl 6 (by decide)]
    change 0+W.coeff 0*L.coeff 6+W.coeff 1*L.coeff 5+W.coeff 2*L.coeff 4+W.coeff 3*L.coeff 3+W.coeff 4*L.coeff 2=_
    rw [h3,hw.top]
    ring
  have e8 : (X^3*W).coeff 8=W.coeff 5 := by
    rw [show (8:ℕ)=5+3 by decide,coeff_X_pow_mul]
  have m8 : (W*L).coeff 8=W.coeff 2*L.coeff 6+L.coeff 4 := by
    rw [coeff_window hw.degree.le hl 8 (by decide)]
    change 0+W.coeff 2*L.coeff 6+W.coeff 3*L.coeff 5+W.coeff 4*L.coeff 4=_
    rw [h3,hw.top]
    ring
  dsimp only
  rw [hB]
  simp only [tenCut,cut,coeff_add,coeff_sub,coeff_zero,coeff_C_mul,e3,e5,e6,e8,
    h3,h5,h6,h8,m3,m5,m6,m8,tenTop,top30,top29,tenA,tenB,tenJ,e]
  ring

#print axioms ten_base_exact

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {R : Type} [CommRing R]

theorem ten_aux_grade (g : Grade R) {T V W P L O : R[X]} {s r p : R}
    (ht : g.Good T) (hv : g.Good V) (hw : g.Good W) (hp : g.Good P) (hl : g.Good L)
    (ho : g.Good O) (hs : g.pure 2 s) (hr : g.pure 1 r) (hπ : g.pure 0 p) :
    g.pure 3 (tenCut V W O) ∧ g.pure 3 (tenCut V W P) ∧
    g.pure 3 (tenCut V W (lowOne T V W P (p*s) (p*r))) ∧
    g.pure 3 (tenCut V W (tenErr T V W P L p s r)) := by
  have num (n : ℕ) : g.pure 0 (n:R) := by
    induction n with
    | zero => rw [Nat.cast_zero];exact g.zero 0
    | succ n ih => rw [Nat.cast_succ];exact g.add ih g.one
  have h2 : g.pure 0 (2:R) := num 2
  have h3 : g.pure 0 (3:R) := num 3
  have h8 : g.pure 0 (8:R) := num 8
  have h30 : g.pure 2 (top30 V W) :=
    g.add (g.period (by decide) (g.mul h3 (hv 6))) (g.mul h2 (hw 2))
  have h29 : g.pure 1 (top29 V W) :=
    g.add (g.period (by decide) (g.mul h3 (hv 5))) (g.mul h2 (hw 1))
  have hh (Z : R[X]) (h : g.Good Z) : g.pure 3 (tenCut V W Z) := by
    rw [tenCut,sub_eq_add_neg,sub_eq_add_neg]
    exact g.add (g.add (g.mul h8 (cut_good g hv h 3))
      (g.neg (g.period (by decide) (g.mul h30 (cut_good g hv h 5)))))
      (g.neg (g.period (by decide) (g.mul h29 (cut_good g hv h 6))))
  have hps : g.pure 2 (p*s) := g.mul hπ hs
  have hpr : g.pure 1 (p*r) := g.mul hπ hr
  refine ⟨hh O ho,hh P hp,hh _ (pair_aux_grade g ht hv hw hp hl hps hpr).1,hh _ ?_⟩
  have hU : g.Good (shiftPair s r) :=
    g.good_add (g.mono hs) (by simpa only [pow_one] using g.mono hr)
  have hQ : g.Good (auxQuot V P 0 0) := by
    have hc : g.pure 0 (P.coeff 8-V.coeff 5*P.coeff 11) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hp 8))
        (g.neg (g.period (by decide) (g.mul (hv 5) (hp 11))))
    have he : g.pure 3 (-(P.coeff 11)) := g.neg (g.period (by decide) (hp 11))
    simp only [auxQuot,zero_mul,neg_zero,map_zero,add_zero]
    exact g.good_sub (g.mono he) (g.constant hc)
  have hD : g.Good (tenAux P s r) := by
    have hs' : g.pure 1 (-(s*P.coeff 11)) := g.neg (g.period (by decide) (g.mul hs (hp 11)))
    have hr' : g.pure 0 (r*P.coeff 11) := g.period (by decide) (g.mul hr (hp 11))
    exact g.good_sub (by simpa only [pow_one] using g.mono hs') (g.constant hr')
  have hss : g.pure 0 (s^2) := by
    rw [pow_two]
    exact g.period (by decide) (g.mul hs hs)
  have hc := g.constant hπ
  exact g.good_add (g.good_sub
    (g.good_sub (g.good_sub g.good_zero (g.good_mul (g.constant h2) (g.good_mul hU hl)))
      (g.good_mul hU hQ))
    (g.good_mul (g.good_add hw (g.good_mul hc hU)) hD))
    (g.good_mul hc (g.good_sub (g.good_mul (g.good_mul hU hU) hv) (g.good_mul (g.constant hss) ht)))

#print axioms ten_aux_grade

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
