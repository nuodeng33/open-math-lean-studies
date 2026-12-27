import FirstPeakLayerFactors
import FirstPeakLayerHeadRead

/-! Angular information in the seventh coefficient is retained even when the tenth row is known only modulo the sixth power. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
open Polynomial OrderedB BRowBridge
variable {A : Type} [CommRing A] [Algebra ℚ A]

def evenSlot (i : Fin 11) := i=1 ∨ i=5 ∨ i=8
instance (i : Fin 11) : Decidable (evenSlot i) := by unfold evenSlot;infer_instance

def Fit (z : A) (y : A[X]) (w : RowInput A) :=
  ∀ i : Fin 11, (if evenSlot i then z^2 else 1)*rows y w i=0

variable [Nontrivial A]

theorem unwrap (x : ℕ → A) (hx : x 0^(7+1)=0)
    (e : Fit (x 0) (poly x Y) (data x)) : Equations x := by
  have q0 : 1*(J 7).read x=0 := by rw [J_eq x hx];exact e 0
  have q1 : x 0^2*(J 6).read x=0 := by rw [J_eq x hx];exact e 1
  have q2 : 1*(J 5).read x=0 := by rw [J_eq x hx];exact e 2
  have q3 : 1*(J 3).read x=0 := by rw [J_eq x hx];exact e 3
  have q4 : 1*(R 11).read x=0 := by rw [R_eq x hx];exact e 4
  have q5 : x 0^2*(R 10).read x=0 := by rw [R_eq x hx];exact e 5
  have q6 : 1*(R 9).read x=0 := by rw [R_eq x hx];exact e 6
  have q7 : 1*(R 7).read x=0 := by rw [R_eq x hx];exact e 7
  have q8 : x 0^2*(R 6).read x=0 := by rw [R_eq x hx];exact e 8
  have q9 : 1*(R 5).read x=0 := by rw [R_eq x hx];exact e 9
  have q10 : 1*(R 3).read x=0 := by rw [R_eq x hx];exact e 10
  simp only [one_mul] at q0 q2 q3 q4 q6 q7 q9 q10
  have n : delta9.read x=0 := by rw [delta9,Expr.read_sub,Expr.read_mul,q6,q4,mul_zero,sub_zero]
  have v := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 7 (slot V 5) (zz 2*Expr.lit [(1,1/5), (4100,-2)])=true)
  rw [Expr.read_mul,read_z _ 2 (by decide)] at v
  have g : delta7.read x=0 := by
    have b : (slot V 5).read x*(R 10).read x=0 := by
      rw [v,mul_comm (x 0^2),mul_assoc,q5,mul_zero]
    simp only [delta7,Expr.read_sub,Expr.read_mul,q7,n,b,q4,mul_zero,sub_zero]
  simp only [Equations,pow_zero,one_mul]
  exact ⟨q0,q1,q2,q3,q4,q5,n,g,q8,q9,q10⟩

#print axioms unwrap
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer

/-! A substitute odd scale equal to the cube of z is valid through order seven. Odd rows vanish at zero as well as at both signed solutions. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
open Polynomial
variable {A : Type} [CommRing A] [IsDomain A] [CharZero A]

theorem two_roots (p : A[X]) {w : A} (nw : w≠0) (h : p.eval w=0) (g : p.eval (-w)=0) :
    ∃ f : A[X], p=(X-C w)*((X-C (-w))*f) := by
  obtain ⟨f,hf⟩ := (dvd_iff_isRoot (a:=w) (p:=p)).mpr h
  rw [hf,eval_mul,eval_sub,eval_X,eval_C] at g
  have n : -w-w≠0 := by rw [show -w-w= -2*w by ring];exact mul_ne_zero (by norm_num) nw
  obtain ⟨q,t⟩ := (dvd_iff_isRoot (a:= -w) (p:=f)).mpr ((mul_eq_zero.mp g).resolve_left n)
  exact ⟨q,hf.trans (by rw [t])⟩

theorem valid_scale (p : A[X]) {z w : A} (i : Fin 11) (nz : w≠0) (d : z^3 ∣ w)
    (h : p.eval w=0) (g : p.eval (-w)=0) (zero : ¬evenSlot i → p.eval 0=0) :
    z^8 ∣ (if evenSlot i then z^2 else 1)*p.eval (z^3) := by
  obtain ⟨q,e⟩ := two_roots p nz h g
  rw [e,eval_mul,eval_mul,eval_sub,eval_sub,eval_C,eval_C,eval_X]
  by_cases l : evenSlot i
  · rw [ite_eq_left l]
    obtain ⟨v,hv⟩ := d
    exact ⟨(1-v)*(1+v)*q.eval (z^3),by rw [hv];ring⟩
  have p0 := zero l
  rw [e,eval_mul,eval_mul,eval_sub,eval_sub,eval_C,eval_C,eval_X,zero_sub,zero_sub,neg_neg] at p0
  have q0 := (mul_eq_zero.mp ((mul_eq_zero.mp p0).resolve_left (neg_ne_zero.mpr nz))).resolve_left nz
  obtain ⟨r,hr⟩ := (dvd_iff_isRoot (a:=0) (p:=q)).mpr q0
  rw [ite_eq_right l,hr,eval_mul,eval_sub,eval_X,eval_C]
  obtain ⟨v,hv⟩ := d
  exact ⟨z*(1-v)*(1+v)*r.eval (z^3),by rw [hv];ring⟩

#print axioms two_roots
#print axioms valid_scale
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
