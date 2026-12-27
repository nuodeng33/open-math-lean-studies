import SecondPoleLinkPeakDirectionCheck

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 9600000
set_option maxRecDepth 62000
set_option exponentiation.threshold 2048

variable {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ→R)

def data : RowInput R :=
  ⟨1,b.read x,d.read x,f.read x,g.read x,ξ.read x,t.read x,u.read x,c.read x,s.read x,r.read x⟩

def target (i : Fin 31) := (proposal i.val).read x

theorem coeff_read (i j : ℕ) (v : Expr) :
    (coeffAt i j v).read x=if j=i then v.read x else 0 := by
  unfold coeffAt
  split <;> rfl

variable [Nontrivial R] (hx : x 0^(1+1)=0)
include hx

theorem original : poly x Y=NormalB.target (target x) := by
  rw [←NormalB.centered_series (centered x (by decide) topY)]
  apply congrArg NormalB.target
  funext i
  change (poly x Y).coeff i.val=(proposal i.val).read x
  rw [←slot_read]
  exact Expr.eq_of_agrees x hx (List.all_eq_true.mp gate_Y i.val (List.mem_range.mpr i.isLt))

theorem baseM : poly x Y /ₘ poly x T=poly x M :=
  (division x hx (by decide) topT boundedT boundedM div0).1

theorem baseV : vOf (poly x Y) (poly x T)=poly x V := by
  rw [vOf,baseM x hx,(division x hx (by decide) topT boundedT boundedV div1).1]

theorem baseW : wOf (poly x Y) (poly x T)=poly x W := by
  rw [wOf,baseV x hx,(division x hx (by decide) topV boundedV boundedW div2).1]

theorem readL (i : ℕ) : (L i).read x=(lOf (poly x Y) (poly x T)).coeff i := by
  rw [lOf,baseV x hx,(division x hx (by decide) topV boundedV boundedW div2).2]
  exact value_diff x hx _ boundedV boundedW i

theorem readP (i : ℕ) : (P i).read x=(pOf (poly x Y) (poly x T)).coeff i := by
  rw [pOf,baseM x hx,(division x hx (by decide) topT boundedT boundedV div1).2]
  exact value_diff x hx _ boundedT boundedV i

theorem readH : H.read x=hOf (poly x Y) (poly x T) := by
  simp only [H,hOf,Expr.read_add,Expr.read_sub,Expr.read_mul,slot_read,num_read,map_ofNat,
    baseV x hx,baseW x hx]

theorem sec : sectionT (poly x Y) (data x)=poly x T := by
  have z (q : Expr) (u : Expr.agrees 1 q nul=true) : q.read x=0 := Expr.eq_of_agrees x hx u
  refine section_agrees (centered x (by decide) topY) _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (poly x T).coeff 10=1
    rw [←slot_read,Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 1 (slot T 10) (num 1)=true),
      num_read,map_one]
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 1 (slot T 9) b=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 1 (slot T 8) d=true)
  · rw [←slot_read]
    exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read]
    exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx]
    exact z (L 7) (by decide +kernel)
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 1 (L 6) f=true)
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 1 (L 5) g=true)
  · rw [←readP x hx,←readH x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 1 (P 11) (ξ*H)=true)
  · rw [←readP x hx]
    exact z (P 10) (by decide +kernel)
  rw [←readP x hx 9,←readH x hx,baseV x hx,←slot_read]
  exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 1 (P 9) (slot V 6*ξ*H)=true)

#print axioms data
#print axioms target
#print axioms coeff_read
#print axioms original
#print axioms baseM
#print axioms baseV
#print axioms baseW
#print axioms readL
#print axioms readP
#print axioms readH
#print axioms sec
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional
