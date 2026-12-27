import FirstPeakPoleLayerLabels
import FirstPeakPoleLayerFrame
import FirstPeakPoleLayerCheck0
import FirstPeakPoleLayerCheck1
import FirstPeakPoleLayerCheck2
import FirstPeakPoleLayerCheck3

/-! Recover the constant-zero point, including the three shifted remainder columns used for compensation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 86000
variable {A : Type} [CommRing A] [Algebra ℚ A] [Nontrivial A] (v : ℕ → A)
def node := point (poly v Y) (data v)
variable (hv : v 0^(11+1)=0)
include hv

theorem colV (i : ℕ) : (slot V i).read v=(node v).V.coeff i := by
  rw [slot_read,←v_eq v hv,←sec_eq v hv]
  rfl

theorem colW (i : ℕ) : (slot W i).read v=(node v).W.coeff i := by
  rw [slot_read,←w_eq v hv,←sec_eq v hv]
  rfl

theorem colU : poly v U=wbar (node v).V (node v).W := by
  rw [U_eq v hv,←w_eq v hv,←v_eq v hv,←sec_eq v hv]
  rfl

theorem colM : poly v M=(node v).Y/ₘ(node v).T := by
  rw [←(division v hv (by decide) topT okT okM div0).1,←sec_eq v hv]
  rfl

theorem colL (i : ℕ) : (l i).read v=(node v).L.coeff i := by
  rw [readL v hv,←sec_eq v hv]
  rfl

theorem colP (i : ℕ) : (p i).read v=(pOf (node v).Y (node v).T).coeff i := by
  rw [readP v hv,←sec_eq v hv]
  rfl

theorem colR (i : ℕ) : (row i).read v=(node v).projected i := by
  rw [row,Expr.read_sub,Expr.read_mul,Z_eq v hv,Z_eq v hv,colV v hv]
  rfl

theorem colH : h.read v=(node v).H := by
  simp only [h,Expr.read_mul,Expr.read_add,Expr.read_sub,colV v hv,colW v hv,num_read,
    map_ofNat]
  rfl

theorem colJ : j0.read v=(node v).J := by
  simp only [j0,Expr.read_sub,Expr.read_mul,colL v hv,colW v hv,one,num_read,map_one]
  rfl

theorem colNine : ninth.read v=(node v).ninth := by
  simp only [ninth,Expr.read_sub,Expr.read_mul,colV v hv,colR v hv]
  rfl

theorem colSeven : seventh.read v=(node v).seventh := by
  simp only [seventh,Expr.read_sub,Expr.read_mul,colV v hv,colR v hv,colNine v hv]
  rfl

theorem colSlope : slope.read v=coefficient (node v) 6 := by
  simp only [slope,Expr.read_add,Expr.read_sub,Expr.read_mul,colV v hv,colL v hv,colP v hv,
    num_read,map_ofNat]
  rfl

theorem colOff (i : ℕ) : (off i).read v=offset (node v) i := by
  simp only [off,Expr.read_sub,Expr.read_mul,colV v hv,colR v hv,colNine v hv]
  rfl

theorem col1 (j : ℕ) : (r1 j).read v=
    (shiftR1 ((node v).Y/ₘ(node v).T) (node v).V (wbar (node v).V (node v).W)).coeff j := by
  have a : (node v).V=poly v V := by
    rw [←v_eq v hv,←sec_eq v hv]
    rfl
  rw [←colU v hv,←colM v hv,a,shiftR1,shiftH0,
    (division v hv (by decide) topV okV okHH0 div5).1,
    ←product_eq v hv okU okHH0,←mul1,(division v hv (by decide) topV okV okHH1 div6).2]
  exact value_diff v hv _ okV okHH1 _

theorem col2 (j : ℕ) : (r2 j).read v=
    (shiftR2 ((node v).Y/ₘ(node v).T) (node v).V (wbar (node v).V (node v).W)).coeff j := by
  have a : (node v).V=poly v V := by
    rw [←v_eq v hv,←sec_eq v hv]
    rfl
  rw [←colU v hv,←colM v hv,a,shiftR2,shiftH1,shiftH0,
    (division v hv (by decide) topV okV okHH0 div5).1,
    ←product_eq v hv okU okHH0,←mul1,(division v hv (by decide) topV okV okHH1 div6).1,
    ←product_eq v hv okU okHH1,←mul2,(division v hv (by decide) topV okV okHH2 div7).2]
  exact value_diff v hv _ okV okHH2 _

theorem col3 (j : ℕ) : (r3 j).read v=
    (shiftR3 ((node v).Y/ₘ(node v).T) (node v).V (wbar (node v).V (node v).W)).coeff j := by
  have a : (node v).V=poly v V := by
    rw [←v_eq v hv,←sec_eq v hv]
    rfl
  rw [←colU v hv,←colM v hv,a,shiftR3,shiftH2,shiftH1,shiftH0,
    (division v hv (by decide) topV okV okHH0 div5).1,
    ←product_eq v hv okU okHH0,←mul1,(division v hv (by decide) topV okV okHH1 div6).1,
    ←product_eq v hv okU okHH1,←mul2,(division v hv (by decide) topV okV okHH2 div7).1,
    ←product_eq v hv okU okHH2,←mul3,(division v hv (by decide) topV okV okHH3 div8).2]
  exact value_diff v hv _ okV okHH3 _

theorem colAdjust (i : ℕ) : (adjust i).read v=drift (node v) (data v) i := by
  have uv (j : ℕ) : (slot U j).read v=(wbar (node v).V (node v).W).coeff j := by
    rw [slot_read,colU v hv]
  simp only [adjust,Expr.read_mul,Expr.read_sub,Expr.read_add,read_if,colH v hv,colV v hv,
    col1 v hv,col2 v hv,col3 v hv,uv]
  rfl

#print axioms colH
#print axioms colJ
#print axioms colNine
#print axioms colSeven
#print axioms colSlope
#print axioms colOff
#print axioms colAdjust
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc

/-! Every term of the prescribed order is obtained from the sixteen actual rows, with the common odd factor retained. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 86000
variable {A : Type} [CommRing A] [Algebra ℚ A] [Nontrivial A] (v : ℕ → A)
    (hv : v 0^(11+1)=0)
include hv
omit hv [Nontrivial A] in
theorem read_pair (f : ℕ → Expr) (g0 : ℕ → A)
    (e : ∀ j, (f j).read v=g0 j) : (lift5 f).read v=pair (node v) g0 := by
  rw [lift5,Expr.read_sub,Expr.read_mul,e,e]
  rfl

theorem read_tri (f : ℕ → Expr) (g0 : ℕ → A)
    (e : ∀ j, (f j).read v=g0 j) : (lift3 f).read v=tri (node v) g0 := by
  simp only [lift3,Expr.read_sub,Expr.read_mul,Expr.read_add,e,colW v hv,colP v hv,colJ v hv]
  rfl

theorem program_eq (i : Fin 16) : (program.getD i.val nul).read v=frame (poly v Y) (data v) i := by
  let f (j : ℕ) := (secS (poly v Y) (data v)).coeff j
  have e (j : ℕ) : (small j).read v=f j := J_eq v hv j
  fin_cases i
  · exact e 7
  · exact e 6
  · exact read_pair v small f e
  · exact read_tri v hv small f e
  · exact colR v hv 10
  · exact colNine v hv
  · exact colSlope v hv
  · exact colR v hv 6
  · exact colR v hv 11
  · exact colSeven v hv
  · exact read_pair v off _ (colOff v hv)
  · exact read_tri v hv off _ (colOff v hv)
  · change (nul-h).read v= -(node v).H
    rw [Expr.read_sub,read_zero,colH v hv,zero_sub]
  · exact colJ v hv
  · exact read_pair v adjust _ (colAdjust v hv)
  change (lift3 adjust-t*h).read v=tri (node v) (drift (node v) (data v))-(node v).t*(node v).H
  rw [Expr.read_sub,Expr.read_mul,colH v hv,read_tri v hv adjust _ (colAdjust v hv)]
  rfl

def windows : Fin 16 → RP :=
  ![expr0,expr1,expr2,expr3,expr4,expr5,expr6,expr7,expr8,expr9,expr10,expr11,expr12,expr13,expr14,expr15]

omit hv in
theorem matched (i : Fin 16) :
    Expr.agrees 11 (program.getD i.val nul) (predicted i.val (windows i))=true := by
  fin_cases i
  · exact matched0
  · exact matched1
  · exact matched2
  · exact matched3
  · exact matched4
  · exact matched5
  · exact matched6
  · exact matched7
  · exact matched8
  · exact matched9
  · exact matched10
  · exact matched11
  · exact matched12
  · exact matched13
  · exact matched14
  exact matched15

theorem proper (i : Fin 16) : frame (poly v Y) (data v) i=
    if i.val=1 ∨ i.val=4 ∨ i.val=6 ∨ i.val=7 then value v (windows i)
    else v 0^3*v 16*value v (windows i) := by
  rw [←program_eq v hv,Expr.eq_of_agrees v hv (matched i),predicted]
  split
  · rfl
  rw [Expr.read_mul]
  have h : W29.read v=v 0^3*v 16 :=
    value_atom v (by decide : 15<42) (by decide : 3<64)
  rw [h]
  rfl

#print axioms program_eq
#print axioms matched
#print axioms proper
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.PolarLayer.Calc
