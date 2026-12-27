import FirstPeakThinMatches
import FirstPeakThinSystem

/-! Read the perturbed degree-twelve prefix with its independent odd entry. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 62000000
set_option maxRecDepth 104000
open Polynomial OrderedB BRowBridge Source
variable {R : Type} [CommRing R] [Algebra ℚ R] (v : ℕ → R)

theorem zero_read : nul.read v=0 := rfl

theorem read_if (c : Prop) [Decidable c] (p q : Expr) :
    (if c then p else q).read v=if c then p.read v else q.read v := by
  split <;> rfl

theorem read_joint (f t : ℕ → Expr) (B C : R[X])
    (hf : ∀ i, (f i).read v=B.coeff i) (ht : ∀ i, (t i).read v=C.coeff i) (i : ℕ) :
    (joint f t i).read v=(B*C).coeff i := by
  have eq : ∀ n : ℕ, (sum f t i n).read v=∑ j ∈ Finset.range n, B.coeff j*C.coeff (i-j) := by
    intro n
    induction n with
    | zero => rw [sum,zero_read,Finset.range_zero,Finset.sum_empty]
    | succ n ih => rw [sum,Expr.read_add,ih,Expr.read_mul,hf,ht,Finset.sum_range_succ]
  rw [joint,eq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

def data : RowInput R :=
  ⟨a.read v,b.read v,d.read v,1,g.read v,0,0,0,0,x.read v,r.read v⟩
def point := trial (poly v Y) (data v) (p.read v)

variable [Nontrivial R] (hv : v 0^(8+1)=0)
include hv

theorem v_eq : vOf (poly v Y) (poly v T)=poly v V := by
  rw [vOf,(division v hv (by decide) topT okT okM div0).1,
    (division v hv (by decide) topT okT okV div1).1]

theorem w_eq : wOf (poly v Y) (poly v T)=poly v W := by
  rw [wOf,v_eq v hv,(division v hv (by decide) topV okV okW div2).1]

theorem read_L (j : ℕ) : (L j).read v=(lOf (poly v Y) (poly v T)).coeff j := by
  rw [lOf,v_eq v hv,(division v hv (by decide) topV okV okW div2).2]
  exact value_diff v hv _ okV okW j

theorem read_P (j : ℕ) : (P j).read v=(pOf (poly v Y) (poly v T)).coeff j := by
  rw [pOf,(division v hv (by decide) topT okT okM div0).1,
    (division v hv (by decide) topT okT okV div1).2]
  exact value_diff v hv _ okT okV j

theorem prefix_eq : prefixT (poly v Y) (data v) (p.read v)=poly v T := by
  have z0 (f : Expr) (e : Expr.agrees 8 f nul=true) : f.read v=0 :=
    (Expr.eq_of_agrees v hv e).trans (zero_read _)
  refine free_eq (centered v (by decide) topY) _ _
    ⟨centered v (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read];exact Expr.eq_of_agrees v hv head6
  · rw [←slot_read];exact Expr.eq_of_agrees v hv head5
  · rw [←slot_read]
    exact Expr.eq_of_agrees v hv (by decide +kernel : Expr.agrees 8 (slot T 8) d=true)
  · rw [←slot_read];exact z0 (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z0 (slot T 0) (by decide +kernel)
  · rw [←read_L v hv];exact z0 (L 7) (by decide +kernel)
  · rw [←read_L v hv]
    exact (Expr.eq_of_agrees v hv (by decide +kernel : Expr.agrees 8 (L 6) one=true)).trans
      ((num_read _ _).trans (map_one _))
  · rw [←read_L v hv]
    exact Expr.eq_of_agrees v hv (by decide +kernel : Expr.agrees 8 (L 5) g=true)
  · rw [←read_P v hv]
    exact Expr.eq_of_agrees v hv (by decide +kernel : Expr.agrees 8 (P 11) p=true)
  · rw [←read_P v hv];exact z0 (P 10) (by decide +kernel)
  · rw [←read_P v hv,v_eq v hv,←slot_read]
    exact Expr.eq_of_agrees v hv (by decide +kernel : Expr.agrees 8 (P 9) (slot V 6*p)=true)

theorem colT : poly v T=(point v).T := (prefix_eq v hv).symm
theorem colV : poly v V=(point v).V := by rw [←v_eq v hv,colT v hv];rfl
theorem colW : poly v W=(point v).W := by rw [←w_eq v hv,colT v hv];rfl
theorem colL (i : ℕ) : (L i).read v=(point v).L.coeff i := by rw [read_L v hv,colT v hv];rfl
theorem colP (i : ℕ) : (P i).read v=(pOf (point v).Y (point v).T).coeff i := by
  rw [read_P v hv,colT v hv];rfl
theorem colO (i : ℕ) : (O i).read v=((point v).Y%ₘ(point v).T).coeff i := by
  rw [←colT v hv]
  change _=(poly v Y%ₘpoly v T).coeff i
  rw [(division v hv (by decide) topT okT okM div0).2]
  exact value_diff v hv _ okT okM i

#print axioms read_joint
#print axioms prefix_eq
#print axioms colV
#print axioms colW
#print axioms colP
#print axioms colO
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc

/-! Identify each low coefficient of the linear and quadratic polynomials through the true first correction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 62000000
set_option maxRecDepth 104000
open Polynomial OrderedB BRowBridge Source
variable {R : Type} [CommRing R] [Algebra ℚ R] (v : ℕ → R) [Nontrivial R]
    (hv : v 0^(8+1)=0)
include hv

theorem slotE (i : ℕ) :
    (U i).read v=(Wide.E (point v).W 1 (point v).s (point v).r).coeff i := by
  have px : (point v).s=x.read v := rfl
  have pr : (point v).r=r.read v := rfl
  simp only [U,Expr.read_add,read_if,zero_read,slot_read,colW v hv,
    Wide.E,Wide.B,map_one,one_mul,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,
    mul_ite,mul_one,mul_zero,px,pr,add_assoc]

theorem jcolumn (f : ℕ → Expr) (F : R[X]) (hf : ∀ j, (f j).read v=F.coeff j)
    (i : ℕ) (hi : 3≤ i) :
    (withJ f i).read v=(F*Wide.J (point v).V (pOf (point v).Y (point v).T)
      1 (point v).s (point v).r).coeff i := by
  let d := point v
  let P0 := pOf d.Y d.T
  have hp : P0.coeff 11=p.read v := by
    have hy := centered v (by decide) topY
    exact (prefix_ok hy (data v) (p.read v)).P11
  have gam : gamma.read v= -(P0.coeff 8-d.V.coeff 5*p.read v)-r.read v*p.read v := by
    rw [gamma,Expr.read_sub,Expr.read_sub,Expr.read_sub,Expr.read_mul,Expr.read_mul,
      zero_read,zero_sub,colP v hv,slot_read,colV v hv]
    rfl
  have t : F*Wide.J d.V P0 1 d.s d.r=C (-(p.read v))*(X^3*F)+
      C (-(x.read v*p.read v))*(X^1*F)+C (gamma.read v)*F := by
    rw [Wide.J,hp,gam,show d.s=x.read v from rfl,show d.r=r.read v from rfl]
    simp only [one_mul,neg_one_mul]
    ring
  change _=(F*Wide.J d.V P0 1 d.s d.r).coeff i
  rw [t,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul',ite_eq_left hi,coeff_X_pow_mul',ite_eq_left (by omega)]
  simp only [withJ,Expr.read_add,Expr.read_sub,Expr.read_mul,zero_read,zero_sub,hf]

theorem read_quad (i : ℕ) (hi : 3≤ i) :
    let d := point v
    (quad i).read v=(Wide.quad d.T d.V d.W d.L (pOf d.Y d.T) 1 d.s d.r).coeff i := by
  intro d
  let B := Wide.B d.s d.r
  have x0 : d.s=x.read v := rfl
  have r0 : d.r=r.read v := rfl
  have ub : B*B*d.V=C (d.s^2)*(X^4*d.V)+C (2*d.s*d.r)*(X^3*d.V)+C (d.r^2)*(X^2*d.V) := by
    simp only [B,Wide.B,map_pow,map_mul,map_ofNat]
    ring
  have ul : Wide.Q d.W 1 d.s d.r*d.L=d.W*d.L+
      C (2*d.s)*(X^2*d.L)+C (2*d.r)*(X^1*d.L) := by
    simp only [Wide.Q,Wide.B,one_pow,map_one,map_mul,map_ofNat]
    ring
  have ew : ∀ j, (slot W j).read v=d.W.coeff j := fun j => by rw [slot_read,colW v hv]
  have eq : B*B*d.V=Wide.B d.s d.r*Wide.B d.s d.r*d.V := rfl
  rw [eq] at ub
  rw [Wide.quad,ub,ul,coeff_sub,coeff_sub,coeff_sub,←jcolumn v hv U _ (slotE v hv) i hi,
    coeff_add,coeff_add,coeff_add,coeff_add]
  rw [quad,Expr.read_sub,Expr.read_sub,Expr.read_sub,Expr.read_add,Expr.read_add,read_if,
    ←read_joint v (slot W) L d.W d.L ew (colL v hv)]
  simp only [Expr.read_add,Expr.read_mul,num_read,map_ofNat,zero_read,slot_read,
    colV v hv,colT v hv,colL v hv,coeff_C_mul,coeff_X_pow_mul',
    ite_eq_left hi,ite_eq_left (by omega : 2≤ i),ite_eq_left (by omega : 1≤ i)]
  by_cases k0 : 4≤ i
  · rw [ite_eq_left k0,ite_eq_left k0]
    simp only [sq,x0,r0]
  rw [ite_eq_right k0,ite_eq_right k0,mul_zero]
  simp only [sq,x0,r0]

theorem read_linear (i : ℕ) (hi : 3≤ i) :
    let d := point v
    (linear i).read v=(Wide.lin d.T d.V d.W (pOf d.Y d.T) 1 d.s d.r).coeff i := by
  intro d
  let P0 := pOf d.Y d.T
  have x0 : d.s=x.read v := rfl
  have r0 : d.r=r.read v := rfl
  have ew : ∀ j, (slot W j).read v=d.W.coeff j := fun j => by rw [slot_read,colW v hv]
  have et : ∀ j, (slot T j).read v=d.T.coeff j := fun j => by rw [slot_read,colT v hv]
  have ul : Wide.E d.W 1 d.s d.r*P0=d.W*P0+C d.s*(X^2*P0)+C d.r*(X^1*P0) := by
    simp only [Wide.E,Wide.B,map_one]
    ring
  rw [Wide.lin,coeff_add,←jcolumn v hv _ _ et i hi,ul,coeff_add,coeff_add,
    coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),
    coeff_X_pow_mul',ite_eq_left (by omega),←read_joint v (slot W) P d.W P0 ew (colP v hv)]
  simp only [linear,Expr.read_add,Expr.read_mul,colP v hv,x0,r0]
  rfl

theorem read_lower (i : ℕ) (hi : 3≤ i) :
    let d := point v
    (lower i).read v=(Wide.lower d.T d.V d.W d.L (pOf d.Y d.T) (d.Y%ₘd.T)
      (z.read v) 1 d.s d.r).coeff i := by
  intro d
  rw [Wide.lower,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,sq,lower,Expr.read_add,Expr.read_sub,
    Expr.read_mul,Expr.read_mul,Expr.read_mul,read_quad v hv i hi,read_linear v hv i hi,colO v hv]

#print axioms slotE
#print axioms jcolumn
#print axioms read_quad
#print axioms read_linear
#print axioms read_lower
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc

/-! The reciprocal fifth quotient column in all three displacement orders. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 62000000
set_option maxRecDepth 104000
open Polynomial OrderedB BRowBridge Source
variable {R : Type} [CommRing R] [Algebra ℚ R] (v : ℕ → R) [Nontrivial R]
    (hv : v 0^(8+1)=0)
include hv

theorem colM : poly v M=(point v).Y/ₘ(point v).T := by
  rw [←(division v hv (by decide) topT okT okM div0).1,colT v hv]
  rfl

theorem colU : poly v W1=wbar (point v).V (point v).W := by
  have ho : value v [(0,1)]=1 := (value_const v 1).trans (map_one _)
  have hz : value v []=0 := rfl
  have e := Expr.eq_of_agrees v hv (by decide +kernel :
    Expr.agrees 8 (slot V 6-slot W 2) (slot W1 2)=true)
  have f := Expr.eq_of_agrees v hv (by decide +kernel :
    Expr.agrees 8 (slot V 5-slot W 1) (slot W1 1)=true)
  simp only [Expr.read_sub,slot_read] at e f
  have e1 : (slot W1 1).read v=value v [(4163,1/8), (16781316,5/8)] := rfl
  have e2 : (slot W1 2).read v=value v [(262145,5/8),
    (7237005577332262213973186563042994240829374041602535252466099000494570602498,1/8)] := rfl
  rw [←colV v hv,←colW v hv,wbar,e,f,←slot_read,←slot_read,e1,e2]
  simp only [poly,W1,List.map_cons,List.map_nil,slotPoly,hz,ho,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

theorem col0 (j : ℕ) : (F0 j).read v=
    (shiftR0 ((point v).Y/ₘ(point v).T) (point v).V).coeff j := by
  rw [←colM v hv,←colV v hv,shiftR0,(division v hv (by decide) topV okV okHH0 div3).2]
  exact value_diff v hv _ okV okHH0 _

theorem col1 (j : ℕ) : (F1 j).read v=
    (shiftR1 ((point v).Y/ₘ(point v).T) (point v).V (wbar (point v).V (point v).W)).coeff j := by
  have a : (point v).V=poly v V := (colV v hv).symm
  rw [←colU v hv,←colM v hv,a,shiftR1,shiftH0,
    (division v hv (by decide) topV okV okHH0 div3).1,
    ←product_eq v hv okW1 okHH0,←show YY1=product 8 W1 HH0 from rfl,(division v hv (by decide) topV okV okHH1 div4).2]
  exact value_diff v hv _ okV okHH1 _

theorem col2 (j : ℕ) : (F2 j).read v=
    (shiftR2 ((point v).Y/ₘ(point v).T) (point v).V (wbar (point v).V (point v).W)).coeff j := by
  have a : (point v).V=poly v V := (colV v hv).symm
  rw [←colU v hv,←colM v hv,a,shiftR2,shiftH1,shiftH0,
    (division v hv (by decide) topV okV okHH0 div3).1,
    ←product_eq v hv okW1 okHH0,←show YY1=product 8 W1 HH0 from rfl,(division v hv (by decide) topV okV okHH1 div4).1,
    ←product_eq v hv okW1 okHH1,←show YY2=product 8 W1 HH1 from rfl,(division v hv (by decide) topV okV okHH2 div5).2]
  exact value_diff v hv _ okV okHH2 _

theorem col3 (j : ℕ) : (F3 j).read v=
    (shiftR3 ((point v).Y/ₘ(point v).T) (point v).V (wbar (point v).V (point v).W)).coeff j := by
  have a : (point v).V=poly v V := (colV v hv).symm
  rw [←colU v hv,←colM v hv,a,shiftR3,shiftH2,shiftH1,shiftH0,
    (division v hv (by decide) topV okV okHH0 div3).1,
    ←product_eq v hv okW1 okHH0,←show YY1=product 8 W1 HH0 from rfl,(division v hv (by decide) topV okV okHH1 div4).1,
    ←product_eq v hv okW1 okHH1,←show YY2=product 8 W1 HH1 from rfl,(division v hv (by decide) topV okV okHH2 div5).1,
    ←product_eq v hv okW1 okHH2,←show YY3=product 8 W1 HH2 from rfl,(division v hv (by decide) topV okV okHH3 div6).2]
  exact value_diff v hv _ okV okHH3 _

theorem read_turn (i : ℕ) : (turn i).read v=Thin.flip (point v) (e.read v) i := by
  simp only [turn,Expr.read_add,Expr.read_mul,col0 v hv,col1 v hv,col2 v hv,col3 v hv,
    Thin.flip,pow_succ,pow_zero,one_mul]

theorem read_extra : extra.read v=Thin.extra (point v) (z.read v) (e.read v) := by
  simp only [extra,Expr.read_sub,Expr.read_mul,read_turn v hv,Thin.extra,sq]
  rfl

#print axioms colU
#print axioms read_turn
#print axioms read_extra
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc
