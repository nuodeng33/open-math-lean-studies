import FirstPeakOcticLabelsCheck
import FirstPeakOcticJetReciprocalTop

/-! Identity at all visible slots of the actual quotient. The first division need only be verified through degree 19, since quotient coefficients below seven cannot affect the octic or the slots used to construct the section. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open Polynomial
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000

namespace Exact
open OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet

variable {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R)
def data : RowInput R :=
  ⟨a.read x,b.read x,d.read x,f.read x,g.read x,0,0,0,0,0,0⟩
def labels (i : Fin 31) := (y i.val).read x
def sample := trial (NormalB.target (labels x)) (data x) (p.read x)
variable [Nontrivial R] (hx : x 0^(0+1)=0)
include hx

theorem missing :
    ((poly x Y /ₘ poly x T)-poly x M).natDegree≤6 := by
  have h := centered x (by decide) topT
  have le : (poly x Y-poly x T*poly x M).natDegree≤18 :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun i hi =>
      check_coeff x hx okT okM div0 i (by omega))
  have e : ((poly x Y-poly x T*poly x M) /ₘ poly x T).natDegree≤6 := by
    rw [natDegree_divByMonic _ h.monic,h.degree];omega
  rw [sub_divByMonic,mul_divByMonic_cancel_left _ h.monic] at e
  exact e

theorem unchanged :
    let e := (poly x Y /ₘ poly x T)-poly x M
    e /ₘ poly x T=0 ∧ e %ₘ poly x T=e := by
  let e := (poly x Y /ₘ poly x T)-poly x M
  have h := centered x (by decide) topT
  have k : e.degree<(poly x T).degree :=
    degree_lt_of_bound (missing x hx) h.monic h.degree (by decide)
  exact ⟨(divByMonic_eq_zero_iff h.monic).mpr k,(modByMonic_eq_self_iff h.monic).mpr k⟩
theorem label_target : poly x Y=NormalB.target (labels x) := by
  rw [←NormalB.centered_series (centered x (by decide) topY)]
  apply congrArg NormalB.target
  funext i
  change (poly x Y).coeff i.val=_
  rw [←slot_read,labels]
  exact Expr.eq_of_agrees x hx (List.all_eq_true.mp labels_ok i.val (List.mem_range.mpr i.isLt))


theorem v_eq : vOf (poly x Y) (poly x T)=poly x V := by
  have k := (unchanged x hx).1
  rw [sub_divByMonic,sub_eq_zero] at k
  rw [vOf,k,(division x hx (by decide) topT okT okV div1).1]

theorem w_eq : wOf (poly x Y) (poly x T)=poly x W := by
  rw [wOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).1]

theorem readL (j : ℕ) : (L j).read x=(lOf (poly x Y) (poly x T)).coeff j := by
  rw [lOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).2]
  exact value_diff x hx _ okV okW j


theorem readP (j : ℕ) (hj : 6<j) : (P j).read x=(pOf (poly x Y) (poly x T)).coeff j := by
  have k := congrArg (fun p : R[X] => p.coeff j) (unchanged x hx).2
  dsimp only at k
  rw [sub_modByMonic,coeff_sub,coeff_eq_zero_above (missing x hx) hj,sub_eq_zero] at k
  rw [pOf,k,(division x hx (by decide) topT okT okV div1).2]
  exact value_diff x hx _ okT okV j

theorem prefix_eq : prefixT (poly x Y) (data x) (p.read x)=poly x T := by
  have z (q : Expr) (u : Expr.agrees 0 q nul=true) : q.read x=0 := Expr.eq_of_agrees x hx u
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (slot T 10) a=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (slot T 9) b=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (slot T 8) d=true)
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx];exact z (L 7) (by decide +kernel)
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (L 6) f=true)
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (L 5) g=true)
  · rw [←readP x hx 11 (by decide)]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 0 (P 11) p=true)
  · rw [←readP x hx 10 (by decide)];exact z (P 10) (by decide +kernel)
  · rw [←readP x hx 9 (by decide),v_eq x hx,←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel :
      Expr.agrees 0 (P 9) (slot V 6*p)=true)



#print axioms missing
#print axioms unchanged
#print axioms label_target
#print axioms prefix_eq
end Exact
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label

/-! Evaluate the recentered high coefficients on their exact polynomial representatives. The first omitted coordinate in the auxiliary word is identically zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open Polynomial
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000

namespace Exact
open OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet

variable {K : Type} [Field K] [CharZero K] (x : ℕ → K)

theorem letters (i : ℕ) (h : i<42) : (sym i).read x=x (i+1) := by
  exact (value_atom x h (by decide : 0<64)).trans (by rw [pow_zero,one_mul])

def values (x : ℕ → K) (i : Fin 31) := (y i.val).read x

theorem readPH : PH.read x=rawPH (values x) (A.read x) (B.read x) := by
  simp only [PH,Expr.read_add,Expr.read_mul,num_read,rawPH,values]
  norm_num [Fin.val_mk]

theorem readPS : PS.read x=rawPS (values x) (A.read x) (B.read x) := by
  simp only [PS,Expr.read_add,Expr.read_mul,num_read,rawPS,values]
  norm_num [Fin.val_mk]

theorem pair (hx : x 0^(0+1)=0) :
    (sample x).J+leading.read x=rawPH (values x) (A.read x) (B.read x) ∧
    (pOf (sample x).Y (sample x).T).coeff 7-2*(sample x).J-leading.read x-
      2*f.read x*g.read x/3=rawPS (values x) (A.read x) (B.read x) := by
  have j : J.read x=(sample x).J := by
    rw [sample,←label_target x hx,trial,prefix_eq x hx]
    simp only [J,Expr.read_sub,Expr.read_mul,readL x hx,slot_read,←w_eq x hx]
    rfl
  have q : (P 7).read x=(pOf (sample x).Y (sample x).T).coeff 7 := by
    rw [sample,←label_target x hx,trial,prefix_eq x hx]
    exact readP x hx 7 (by decide)
  have e := Expr.eq_of_agrees x hx j_ok
  have r := Expr.eq_of_agrees x hx p_ok
  rw [Expr.read_add,j,readPH] at e
  simp only [Expr.read_sub,Expr.read_mul,num_read,j,q,readPS] at r
  norm_num at r
  exact ⟨e,by linear_combination r⟩

#print axioms letters
#print axioms readPH
#print axioms readPS
#print axioms pair
end Exact
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label

/-! Read the constant and linear coefficients in the true quadratic high equation. No power of the primary scale has been discarded. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open Polynomial
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000

namespace Exact
open OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet

open Jet.InverseX (base h0 h1)
variable {K : Type} [Field K] [CharZero K] {Y₀ : K[X]} {w : RowInput K}

def entries (y : K[X]) (i : Fin 31) := y.coeff i.val
def book (y : K[X]) (w : RowInput K) : ℕ → K
  | 0 => 0
  | 1 => Force.evenHead y w
  | 2 => Force.oddHead y w
  | 3 => w.f
  | 4 => w.g
  | n+5 => y.coeff n

theorem equation (hy : Centered Y₀ 32) (hd : w.d=1) :
    let a := Force.evenHead Y₀ w
    let b := Force.oddHead Y₀ w
    let H := Force.valueH Y₀ w
    h1 Y₀ w+H=rawPH (entries Y₀) a b ∧
      h0 Y₀ w-2*h1 Y₀ w-H-2*w.f*w.g/3=rawPS (entries Y₀) a b := by
  let x := book Y₀ w
  have xv (i : Fin 31) : values x i=Y₀.coeff i.val := by
    rw [values,y,letters _ _ (by omega)]
    rw [show 4+i.val+1=i.val+5 by omega]
    unfold x;rw [book]
  have y0 : values x=entries Y₀ := funext xv
  have y1 : NormalB.target (labels x)=Y₀ :=
    (congrArg NormalB.target (show labels x=entries Y₀ from y0)).trans (NormalB.centered_series hy)
  have y2 (i : ℕ) (h : i<31) : (y i).read x=Y₀.coeff i := xv ⟨i,h⟩
  have a0 : A.read x=Force.evenHead Y₀ w := letters x 0 (by decide)
  have b0 : B.read x=Force.oddHead Y₀ w := letters x 1 (by decide)
  have f0 : f.read x=w.f := letters x 2 (by decide)
  have g0 : g.read x=w.g := letters x 3 (by decide)
  have ah : a.read x=w.a := by
    rw [a,Expr.read_add,Expr.read_mul,num_read,a0,y2 30 (by decide)]
    norm_num [Force.evenHead];ring
  have bh : b.read x=w.b := by
    rw [b,Expr.read_add,Expr.read_mul,num_read,b0,y2 29 (by decide)]
    norm_num [Force.oddHead];ring
  have hs : leading.read x=Force.valueH Y₀ w := by
    simp only [leading,Expr.read_sub,Expr.read_add,Expr.read_mul,num_read,a0,b0,
      y2 27 (by decide),y2 29 (by decide),y2 30 (by decide)]
    norm_num [Force.valueH,Force.signal];ring
  have dx : data x=stub w 0 0 0 0 := by
    rw [data,ah,bh,f0,g0,d,num_read,map_one,←hd]
    rfl
  let W := base w 0
  have ty : (sample x).T=sectionT Y₀ W := by
    rw [sample,y1,dx]
    have e := recovers_section Y₀ W
    rw [show W.x=0 from rfl,zero_mul] at e
    exact e
  have t : (sample x).Y=Y₀ := y1
  have j : (sample x).J=h1 Y₀ w := by
    rw [Division.J,Division.k,Division.l,Division.W,Division.L,t,ty]
    rw [show (sample x).G=w.g from g0,show (sample x).F=w.f from f0]
    rfl
  have k := pair x (by change (0:K)^(0+1)=0;norm_num)
  rw [t,ty,j,hs,a0,b0,f0,g0,y0] at k
  exact k

#print axioms equation
end Exact
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
