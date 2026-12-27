import FirstPeakOcticMidCert
import FirstPeakOcticMidDense
/-! The reduced sparse tail is certified one interval at a time. Sign and
denominator are not used by the strict monomial bound. The scalar identity
is checked for every field of characteristic zero before using the weights. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid.Dense
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
open MultiplicationBudget.BReflection.GeometricMass.Peak.Integer Fast
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 72000

def tail (d : ℚ) : IP → RP
  | [] => []
  | (k,c)::p => (k,(c:ℚ)/d)::tail d p

theorem tail_append (d : ℚ) : ∀ a b, tail d (a++b)=tail d a++tail d b
  | [],_ => rfl
  | (m,c)::p,b => by rw [List.cons_append,tail,tail,tail_append d p b,List.cons_append]

theorem all_append (d : Criterion) (s : Index) (p q : RP) :
    d.all s (p++q)=(d.all s p && d.all s q) := List.all_append

theorem screen_append (k : ℕ) (p q : RP) : screened k (p++q)=(screened k p && screened k q) :=
  List.all_append

variable {K : Type} [CommRing K] [Algebra ℚ K]

theorem scale_tail (x : ℕ → K) {d : ℚ} (hd : d≠0) :
    ∀ p, scalar x p=algebraMap ℚ K d*value x (tail d p)
  | [] => by simp [tail,value,scalar,evalR]
  | (m,c)::p => by
    have h : algebraMap ℚ K d * algebraMap ℚ K ((c:ℚ)/d)=(c:K) := by
      rw [←map_mul,mul_div_cancel₀ _ hd,map_intCast]
    rw [tail,scalar,scale_tail x hd p]
    unfold value
    rw [evalR,mul_add,←mul_assoc,h]

def Agrees (e f : Expr) : Prop :=
  ∀ {L : Type} [CommRing L] [Algebra ℚ L] (x : ℕ → L), x 0^(0+1)=0 → e.read x=f.read x

theorem compare {d : ℚ} {a b : Expr} {t p h : IP} {q : RP} (hd : d≠0)
    (main : Code d a t) (ct : Expr.agrees 0 b (.lit q)=true)
    (c : scaleRat d q=rat h) (sum : plus h p=t) :
    Agrees a (b+Expr.lit (tail d p)) := by
  intro F _ _ x hx
  have e := main x hx
  rw [←sum,plus,scalar_aux,scale_tail x hd p,←scalar_rat,←c,evalR_scale] at e
  have eq : algebraMap ℚ F d*a.read x=algebraMap ℚ F d*(b+Expr.lit (tail d p)).read x := by
    rw [Expr.read_add,Expr.eq_of_agrees x hx ct,mul_add]
    exact e.symm
  have r := congrArg (algebraMap ℚ F d⁻¹ * ·) eq
  rw [←mul_assoc,←mul_assoc,←map_mul,inv_mul_cancel₀ hd,map_one,one_mul,one_mul] at r
  exact r

structure Proven (d : Criterion) (s : Index) (i : Fin 14) (b : Expr) (p : RP) : Prop where
  exactRow : Agrees (corrected i.val) (b+Expr.lit p)
  support : d.all s p=true

variable {L Γ : Type} [Field L] [CharZero L] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation L Γ} {z : ℕ → L} {F : Frame Γ} {i : Fin 14}
    {d : Criterion} {s : Index} {b : Expr} {p : RP} {k : L}

namespace Proven
variable (w : Proven d s i b p) (h : SourceData v z) (u : v k≤F.cost s)
include w h u

theorem error {y : ℕ → L} (g : Criterion.Fits F v y d) (e : Calc.value y p=Calc.value z p) :
    v (k*(b.read z+removed z i.val))<1 := by
  have t := w.exactRow z h.zero
  rw [zero_corrected h.link h.solution i,Expr.read_add] at t
  change -removed z i.val=b.read z+Calc.value z p at t
  have m := g.remainder h.rational s k u p w.support
  rw [e,show Calc.value z p= -(b.read z+removed z i.val) by linear_combination -t,
    mul_neg,v.map_neg] at m
  exact m

theorem low (a : screened 5 p=true) (c : screened 7 p=true) (g : FitExcept F v z d) :
    v (k*(b.read z+removed z i.val))<1 :=
  w.error h u g.omit_both ((unchanged _ 5 p a).trans (unchanged _ 7 p c))

theorem free (c : screened 7 p=true) (g : FitExcept F v z d)
    (x : v (z 5)≤F.cost (d.letters 5)) :
    v (k*(b.read z+removed z i.val))<1 :=
  w.error h u (g.omit_u x) (unchanged _ 7 p c)

#print axioms error
#print axioms low
#print axioms free
end Proven

#print axioms scale_tail
#print axioms compare
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid.Dense
