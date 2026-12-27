import SixthBranchQuadratic
import SecondPoleLinkPeakTrial
import SecondPoleLinkRows
import SixthBranchComplete
import SecondFiniteScalePolynomialGrade
import FirstPeakReduction

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Lift
open MF25.ReflectionSixthPacket.Lift.Poly
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 13500

section
variable {A E : Type} [CommRing A] [CommRing E]

def peakAux (V : A) (φ : A→+*E) (o : E) (sq : o^2=φ V) :
    QuadraticAlgebra A V 0→+*E where
  toFun z := φ z.re+o*φ z.im
  map_zero' := by simp
  map_one' := by
    change φ 1+o*φ 0=1
    rw [map_one,map_zero,mul_zero,add_zero]
  map_add' := by intro x y;simp;ring
  map_mul' := by
    intro x y
    simp [←sq]
    ring

theorem peak_generic_map [Algebra ℚ A] [Algebra ℚ E] [Nontrivial A]
    (φ : A→+*E) (m : AffineB.Labels A) (x : Column A) (Z o : A) (i : Fin 11) :
    φ (Source.generic m x Z o i)=Source.generic (φ ∘ m) (φ ∘ x) (φ Z) (φ o) i := by
  let f := rat φ
  have a : φ ∘ Source.labels m Z o (x 10)=
      Source.labels (φ ∘ m) (φ Z) (φ o) ((φ ∘ x) 10) := by
    funext j
    unfold Source.labels
    simp only [Function.comp_apply]
    split <;> simp only [map_mul,map_pow]
  have b : mapInput f (Source.inputs x o)=Source.inputs (φ ∘ x) (φ o) := by
    have h : φ (algebraMap ℚ A (2/27))=algebraMap ℚ E (2/27) := f.commutes _
    simp only [mapInput,Source.inputs,Function.comp_apply,f,rat,
      AlgHom.coe_mk,map_mul,map_zero,map_one,map_add,h]
  have p := Source.equations_map f (NormalB.target_top (Source.labels m Z o (x 10)))
    (Source.inputs x o) (x 5) (o*x 7) i
  rw [NormalB.target_map,b,map_mul] at p
  change Source.equations (NormalB.target (φ ∘ Source.labels m Z o (x 10)))
    (Source.inputs (φ ∘ x) (φ o)) (φ (x 5)) (φ o*φ (x 7)) i=φ (Source.generic m x Z o i) at p
  rw [a] at p
  exact p.symm
end

open MvPolynomial
variable {K : Type} [Field K] [CharZero K]

theorem peak_both_map {E : Type} [CommRing E] [Algebra ℚ E]
    (γ : K→+*E) (m : AffineB.Labels K) (x : Column E) (Z o : E) (sq : o^2=x 4) (i : Fin 11) :
    let f := eval₂Hom γ (fill x Z)
    f (Source.both m i).re+o*f (Source.both m i).im=Source.generic (γ ∘ m) x Z o i := by
  let f := eval₂Hom γ (fill x Z)
  have h : o^2=f (X 4) := by unfold f;rw [eval₂Hom_X'];exact sq
  let φ := peakAux (X 4) f o h
  have c (t : Source.B K) : φ (Source.liftC t)=f t := by
    change f t+o*f 0=_
    rw [map_zero,mul_zero,add_zero]
  have a : φ ∘ ((Source.liftC.comp C) ∘ m)=γ ∘ m := by
    funext j
    change φ (Source.liftC (C (m j)))=_
    rw [c]
    exact eval₂Hom_C _ _ _
  have b : φ ∘ (Source.liftC ∘ X ∘ Fin.castSucc)=x := by
    funext j
    change φ (Source.liftC (X j.castSucc))=_
    rw [c]
    unfold f
    rw [eval₂Hom_X',fill,Fin.lastCases_castSucc]
  have z : φ (Source.liftC (X 11))=Z := by
    rw [c]
    unfold f
    rw [eval₂Hom_X']
    rfl
  have r : φ Source.qO=o := by
    change f 0+o*f 1=o
    rw [map_zero,map_one,mul_one,zero_add]
  change φ (Source.both m i)=_
  rw [Source.both,peak_generic_map,a,b,z,r]

local instance localPeakPoly (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

/-- Read the original polynomial block at G²=0. The square-zero
direction detects the imaginary coordinate without dividing by ε. -/
theorem peak_polynomial_of_jet (m : AffineB.Labels K) (x : Column K) (Z g : K)
    (h4 : x 4=0) (hg : g≠0)
    (jet : let j := TrivSqZeroExt.inlHom K K
           Source.generic (j ∘ m) (j ∘ x) (j Z) (⟨0,g⟩:DualNumber K)=0) :
    atPoint (Source.polynomial m) (RingHom.id K) x Z=0 := by
  let j := TrivSqZeroExt.inlHom K K
  let o : DualNumber K := ⟨0,g⟩
  let f := eval₂Hom (RingHom.id K) (fill x Z)
  have sq : o^2=(j ∘ x) 4 := by
    rw [Function.comp_apply,h4,map_zero,sq]
    apply TrivSqZeroExt.ext
    · exact zero_mul _
    change 0*g+g*0=0
    rw [zero_mul,mul_zero,zero_add]
  have val (t : Source.B K) : j (f t)=eval₂Hom j (fill (j ∘ x) (j Z)) t := by
    unfold f
    rw [map_eval₂Hom,RingHom.comp_id]
    exact eval₂Hom_congr rfl (fill_map j x Z) rfl
  funext i
  have he := peak_both_map j m (j ∘ x) (j Z) o sq i
  dsimp only at he
  change Source.generic (j ∘ m) (j ∘ x) (j Z) o=0 at jet
  rw [jet,Pi.zero_apply,←val,←val] at he
  change f (if i.val=5 ∨ i.val=8 then (Source.both m i).re else (Source.both m i).im)=0
  split
  · have h := congrArg TrivSqZeroExt.fst he
    change f (Source.both m i).re+0*f (Source.both m i).im=0 at h
    rwa [zero_mul,add_zero] at h
  have h := congrArg TrivSqZeroExt.snd he
  change 0+(0*0+g*f (Source.both m i).im)=0 at h
  rw [zero_add,zero_mul,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left hg

#print axioms peakAux
#print axioms peak_generic_map
#print axioms peak_both_map
#print axioms peak_polynomial_of_jet
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Lift
open MF25.ReflectionSixthPacket.Lift.Poly
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 13500
open MF25.ReflectionSixthPacket.Lift.Poly.Weighted
open Polynomial
local instance localPeakCurve (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

/- A scalar readout of the actual square-zero equations, over an
arbitrary coefficient algebra, including the valuation ring itself. -/
variable {A R : Type} [CommRing A] [CommRing R] [Algebra ℚ A] [Algebra ℚ R]

def peakTrace (m : AffineB.Labels A) (x : Column A) (Z : A) (i : Fin 11) :=
  let j := TrivSqZeroExt.inlHom A A
  let z := Source.generic (j ∘ m) (j ∘ x) (j Z) (⟨0,1⟩:DualNumber A) i
  if i.val=5 ∨ i.val=8 then z.fst else z.snd

theorem peak_trace_map [Nontrivial A] (f : A→+*R)
    (m : AffineB.Labels A) (x : Column A) (Z : A) (i : Fin 11) :
    f (peakTrace m x Z i)=peakTrace (f ∘ m) (f ∘ x) (f Z) i := by
  let j := TrivSqZeroExt.inlHom A A
  let k := TrivSqZeroExt.inlHom R R
  let g := finiteDualScaleMap f 1
  let o : DualNumber A := ⟨0,1⟩
  let z := Source.generic (j ∘ m) (j ∘ x) (j Z) o i
  have hj (a : A) : g (j a)=k (f a) := by
    apply TrivSqZeroExt.ext
    · rfl
    change 1*f 0=0
    rw [map_zero,one_mul]
  have h := peak_generic_map g (j ∘ m) (j ∘ x) (j Z) o i
  have e : g o=(⟨0,1⟩:DualNumber R) := by
    apply TrivSqZeroExt.ext
    · exact map_zero f
    change 1*f 1=1
    rw [map_one,one_mul]
  rw [e,hj,show g ∘ (j ∘ m)=k ∘ (f ∘ m) from funext (fun i=>hj (m i)),
    show g ∘ (j ∘ x)=k ∘ (f ∘ x) from funext (fun i=>hj (x i))] at h
  unfold peakTrace
  dsimp only
  rw [←h]
  split
  · rfl
  exact (one_mul (f z.snd)).symm

def peakCurve (m : AffineB.Labels A) (x : Column A) (i : Fin 11) : A[X] :=
  peakTrace (C ∘ m) (raised firstWeight X (C ∘ x)) X i

theorem peak_curve_map [Nontrivial A] (f : A→+*R)
    (m : AffineB.Labels A) (x : Column A) (i : Fin 11) :
    (peakCurve m x i).map f=peakCurve (f ∘ m) (f ∘ x) i := by
  let g := Polynomial.mapRingHom f
  have a : g ∘ (C ∘ m)=C ∘ (f ∘ m) := funext (fun _=>map_C _)
  have b : g ∘ raised firstWeight X (C ∘ x)=raised firstWeight X (C ∘ (f ∘ x)) := by
    funext j
    simp [g,raised]
  change g (peakCurve m x i)=_
  rw [peakCurve,peak_trace_map,a,b,show g X=X from map_X f]
  rfl

variable {K : Type} [Field K] [CharZero K]

theorem peak_trace_polynomial (γ : K→+*A) (m : AffineB.Labels K)
    (x : Column A) (h4 : x 4=0) (Z : A) (i : Fin 11) :
    peakTrace (γ ∘ m) x Z i=atPoint (Source.polynomial m) γ x Z i := by
  let j := TrivSqZeroExt.inlHom A A
  let o : DualNumber A := ⟨0,1⟩
  let f := MvPolynomial.eval₂Hom γ (fill x Z)
  have hh : o^2=(j ∘ x) 4 := by
    rw [Function.comp_apply,h4,map_zero,sq]
    apply TrivSqZeroExt.ext
    · exact zero_mul _
    change 0*1+1*0=0
    rw [zero_mul,mul_zero,zero_add]
  have val (t : Source.B K) :
      j (f t)=MvPolynomial.eval₂Hom (j.comp γ) (fill (j ∘ x) (j Z)) t := by
    unfold f
    rw [MvPolynomial.map_eval₂Hom]
    exact MvPolynomial.eval₂Hom_congr rfl (fill_map j x Z) rfl
  have he := peak_both_map (j.comp γ) m (j ∘ x) (j Z) o hh i
  dsimp only at he
  rw [←val,←val,show j.comp γ ∘ m=j ∘ (γ ∘ m) from rfl] at he
  unfold peakTrace
  dsimp only
  rw [←he]
  unfold atPoint Source.polynomial
  split
  · change f (Source.both m i).re+0*f (Source.both m i).im=_
    rw [zero_mul,add_zero]
  change 0+(0*0+1*f (Source.both m i).im)=_
  rw [zero_add,zero_mul,zero_add,one_mul]

theorem peak_curve_eval (m : AffineB.Labels K) (x : Column K) (h4 : x 4=0)
    (s : K) (i : Fin 11) :
    (peakCurve m x i).eval s=
      atPoint (Source.polynomial m) (RingHom.id K) (raised firstWeight s x) s i := by
  let f := evalRingHom s
  have a : f ∘ (C ∘ m)=RingHom.id K ∘ m := funext (fun _=>eval_C)
  have b : f ∘ raised firstWeight X (C ∘ x)=raised firstWeight s x := by
    funext j
    change f (X^firstWeight j*C (x j))=s^firstWeight j*x j
    rw [map_mul,map_pow,show f X=s from eval_X,show f (C (x j))=x j from eval_C]
  have e4 : raised firstWeight s x 4=0 := by rw [raised,h4,mul_zero]
  change f (peakCurve m x i)=_
  rw [peakCurve,peak_trace_map,a,b,show f X=s from eval_X,peak_trace_polynomial _ _ _ e4]

#print axioms peakTrace
#print axioms peak_trace_map
#print axioms peakCurve
#print axioms peak_curve_map
#print axioms peak_trace_polynomial
#print axioms peak_curve_eval
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Lift
open MF25.ReflectionSixthPacket.Lift.Poly
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 13500
open MF25.ReflectionSixthPacket.Lift.Poly.Weighted
open MF25.ReflectionSixthPacket.RatJet MF25.ReflectionSixthPacket.RatJet.Sixth
open Polynomial

variable {K : Type} [Field K] [CharZero K]

theorem peak_curve_variable (m : AffineB.Labels K) (x : Column K) (h4 : x 4=0) (i : Fin 11) :
    peakCurve m x i=(jet (Source.polynomial m i) firstWeight 1).map
      (MvPolynomial.eval₂Hom (RingHom.id K) x) := by
  let f := MvPolynomial.eval₂Hom (RingHom.id K) x
  let g := Polynomial.mapRingHom f
  have a : g.comp (C.comp (MvPolynomial.C : K →+* Plane K))=C := by
    apply RingHom.ext
    intro t
    simp [g,f]
  have b : g ∘ raised firstWeight X (C ∘ (MvPolynomial.X : Column (Plane K)))=
      raised firstWeight X (C ∘ x) := by
    funext j
    simp [raised,g,f]
  have c : g X=X := map_X f
  have e : raised firstWeight X (C ∘ x) 4=0 := by
    rw [raised,Function.comp_apply,h4,map_zero,mul_zero]
  rw [peakCurve,peak_trace_polynomial C m _ e]
  change _=g (jet _ _ _)
  rw [←Source.Sample.test_point]
  change _=g (atPoint (Source.polynomial m) (C.comp (MvPolynomial.C : K →+* Plane K))
    (raised firstWeight X (C ∘ (MvPolynomial.X : Column (Plane K)))) X i)
  rw [atPoint_map,a,b,c]

theorem peak_curve_row (m : AffineB.Labels K) (hm : m 29=1) (x : Column K)
    (h4 : x 4=0) (i : Fin 11) (n : ℕ) (hn : n≤order i) :
    (peakCurve m x i).coeff n=
      if n=order i then evalR 42 (pack (Labels.six m) x) (First.table.row i) else 0 := by
  rw [peak_curve_variable m x h4 i,coeff_map,(Labels.exact_jets m hm).first i n hn]
  split
  · exact initial_eval (RingHom.id K) (Labels.six m) x _
  exact map_zero _

variable {A : ValuationSubring K}

omit [CharZero K] in
theorem peak_curve_vanish (P : A[X]) (s : A) (hs : s≠0) (hz : IsLocalRing.residue A s=0)
    (hp : P.eval s=0) (n : ℕ) (h : ∀ i<n, P.coeff i=0) :
    IsLocalRing.residue A (P.coeff n)=0 := by
  induction n generalizing P with
  | zero =>
    have e := congrArg (Polynomial.eval s) (divX_mul_X_add P)
    rw [eval_add,eval_mul,eval_X,eval_C,hp] at e
    have h0 := congrArg (IsLocalRing.residue A) e
    rwa [map_add,map_mul,hz,mul_zero,zero_add,map_zero (IsLocalRing.residue A)] at h0
  | succ n ih =>
    have a : P.coeff 0=0 := h 0 (Nat.zero_lt_succ n)
    have e := congrArg (Polynomial.eval s) (divX_mul_X_add P)
    rw [a,map_zero,add_zero,eval_mul,eval_X,hp] at e
    have hf : P.divX.eval s=0 := (mul_eq_zero.mp e).resolve_right hs
    rw [←coeff_divX]
    exact ih _ hf (fun j hj=>by rw [coeff_divX];exact h (j+1) (by omega))

open IsLocalRing
theorem peak_curve_residue [Algebra ℚ A] [CharZero (ResidueField A)]
    (m : AffineB.Labels A) (hm : m 29=1) (x : Column A) (h4 : x 4=0)
    (s : A) (hs : s≠0) (hz : IsLocalRing.residue A s=0)
    (sol : atPoint (Source.polynomial (A.subtype ∘ m)) (RingHom.id K)
      (raised firstWeight (A.subtype s) (A.subtype ∘ x)) (A.subtype s)=0) :
    First.table.rows (pack (Labels.six (IsLocalRing.residue A ∘ m)) (IsLocalRing.residue A ∘ x)) := by
  have h4' : (A.subtype ∘ x) 4=0 := by rw [Function.comp_apply,h4,map_zero]
  have h29' : (A.subtype ∘ m) 29=1 := by rw [Function.comp_apply,hm,map_one]
  intro i
  have hp : (peakCurve m x i).eval s=0 := by
    apply Subtype.ext
    change A.subtype _=A.subtype 0
    rw [←eval_map_apply,peak_curve_map,peak_curve_eval _ _ h4',sol,Pi.zero_apply,map_zero]
  have below (j : ℕ) (hj : j<order i) : (peakCurve m x i).coeff j=0 := by
    apply Subtype.ext
    change A.subtype _=A.subtype 0
    rw [←coeff_map,peak_curve_map,peak_curve_row _ h29' _ h4' _ _ hj.le,
      ite_eq_right hj.ne,map_zero]
  have he := peak_curve_vanish _ _ hs hz hp (order i) below
  have h4'' : (IsLocalRing.residue A ∘ x) 4=0 := by rw [Function.comp_apply,h4,map_zero]
  have h29'' : (IsLocalRing.residue A ∘ m) 29=1 := by rw [Function.comp_apply,hm,map_one]
  rw [←coeff_map,peak_curve_map,peak_curve_row _ h29'' _ h4'' _ _ le_rfl,
    ite_eq_left rfl] at he
  exact he

#print axioms peak_curve_variable
#print axioms peak_curve_row
#print axioms peak_curve_vanish
#print axioms peak_curve_residue
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.BRowBridge
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Lift
open MF25.ReflectionSixthPacket.Lift.Poly
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 13500
open MF25.ReflectionSixthPacket.Lift.Poly.Weighted
open MF25.ReflectionSixthPacket.RatJet MF25.ReflectionSixthPacket.RatJet.Sixth
open IsLocalRing
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance localPeakForce (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]

def peakPacketWeight (j : Fin 31) :=
  if j.val%2=0 then (32-j.val)/2 else (29-j.val)/2

def peakRaised (m : Fin 31→K) (r : K) (j : Fin 31) := r^peakPacketWeight j*m j

theorem peak_change_scale (m : Fin 31→K) (x : Column K) (Z s r g : K)
    (h : s*r=Z) :
    let j := TrivSqZeroExt.inlHom K K
    let o : DualNumber K := ⟨0,g⟩
    Source.generic (j ∘ peakRaised m r) (j ∘ x) (j s) o=
      Source.generic (j ∘ m) (j ∘ x) (j Z) o := by
  let j := TrivSqZeroExt.inlHom K K
  let o : DualNumber K := ⟨0,g⟩
  have e : Source.labels (j ∘ peakRaised m r) (j s) o ((j ∘ x) 10)=
      Source.labels (j ∘ m) (j Z) o ((j ∘ x) 10) := by
    subst Z
    funext i
    simp only [Source.labels,Function.comp_apply,peakRaised,peakPacketWeight,map_mul,map_pow,mul_pow]
    split <;> simp only [mul_assoc]
  dsimp only [Source.generic]
  rw [e]

variable {A : ValuationSubring K}

/-- Evaluate the monic equations after any admissible reweighting of
the radical. The fifth coordinate records the square-zero constraint. -/
theorem peak_scaled_table [Algebra ℚ A] [CharZero (ResidueField A)]
    {m : Fin 31→K} {x : Column K} {Z g : K}
    (hm : m 29=1) (h4 : x 4=0) (hg : g≠0)
    (jet : let j := TrivSqZeroExt.inlHom K K
           Source.generic (j ∘ m) (j ∘ x) (j Z) (⟨0,g⟩:DualNumber K)=0)
    (s r : K) (hs : s≠0) (ht : A.valuation s<1) (he : s*r=Z)
    (b : Fin 31→A) (hb : A.subtype ∘ b=peakRaised m r)
    (u : Column A) (rep : Reduction.Represents A.subtype firstWeight x s u) :
    First.table.rows (pack (Labels.six (IsLocalRing.residue A ∘ b)) (IsLocalRing.residue A ∘ u)) := by
  let S := liftTo A s ht.le
  have s0 : S≠0 := fun e=>hs (congrArg (fun v:A=>(v:K)) e)
  have z : IsLocalRing.residue A S=0 := by rw [IsLocalRing.residue_eq_zero_iff,A.valuation_lt_one_iff];exact ht
  have hb' : b 29=1 := by
    apply A.subtype_injective
    have e : A.subtype (b 29)=peakRaised m r 29 := congrFun hb 29
    rw [e,peakRaised,show peakPacketWeight 29=0 from rfl,pow_zero,one_mul,hm,map_one]
  have h4' : u 4=0 := by
    have e := (rep 4).symm.trans h4
    apply A.subtype_injective
    rw [map_zero]
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hs)
  apply peak_curve_residue b hb' u h4' S s0 z
  have hx : raised firstWeight (A.subtype S) (A.subtype ∘ u)=x := funext (fun i=>(rep i).symm)
  rw [hx,hb]
  apply peak_polynomial_of_jet _ x s g h4 hg
  exact (peak_change_scale m x Z s r g he).trans jet

omit [CharZero K] in
theorem peak_reduction (A : ValuationSubring K) :
    Reduction A.valuation A.subtype (IsLocalRing.residue A) := by
  refine ⟨A.valuation_le_one,fun z hz=>⟨⟨z,A.mem_of_valuation_le_one z hz⟩,rfl⟩,
    ?_,A.subtype_injective⟩
  intro t
  rw [IsLocalRing.residue_eq_zero_iff,A.valuation_lt_one_iff]
  rfl

theorem peak_force [IsAlgClosed K] [Algebra ℚ A] [CharZero (ResidueField A)]
    {m : Fin 31→K} {x : Column K} {Z g : K}
    (hm : m 29=1) (bound : ∀ j, A.valuation (m j)≤1)
    (h4 : x 4=0) (hg : g≠0) (hZ : Z≠0) (hsmall : A.valuation Z<1)
    (small : ∀ i, A.valuation (x i)<1)
    (jet : let j := TrivSqZeroExt.inlHom K K
           Source.generic (j ∘ m) (j ∘ x) (j Z) (⟨0,g⟩:DualNumber K)=0) :
    ∃ u : Column A, u 4=0 ∧
      First.table.rows (pack (Labels.six (red A ∘ m)) (IsLocalRing.residue A ∘ u)) := by
  have outside (s : K) (hl : A.valuation Z<A.valuation s) (hs : A.valuation s<1)
      (u : Column A) (rep : Reduction.Represents A.subtype firstWeight x s u) :
      ∀ i, IsLocalRing.residue A (u i)=0 := by
    have hp := zero_le.trans_lt hl
    have sn := A.valuation.ne_zero_iff.mp hp.ne'
    let r := Z/s
    have hr : A.valuation r<1 := by
      rw [show r=Z/s from rfl,map_div₀,div_lt_one₀ hp]
      exact hl
    have ub (i : Fin 31) : A.valuation (peakRaised m r i)≤1 := by
      rw [peakRaised,map_mul,map_pow]
      exact (mul_le_of_le_one_right zero_le (bound i)).trans (pow_le_one₀ zero_le hr.le)
    let b := fun i=>liftTo A _ (ub i)
    have he := peak_scaled_table hm h4 hg jet s r sn hs (mul_div_cancel₀ _ sn) b rfl u rep
    have van (i : Fin 31) (hi : peakPacketWeight i≠0) : IsLocalRing.residue A (b i)=0 := by
      rw [IsLocalRing.residue_eq_zero_iff,A.valuation_lt_one_iff]
      change A.valuation (peakRaised m r i)<1
      rw [peakRaised,map_mul,map_pow]
      exact (mul_le_of_le_one_right zero_le (bound i)).trans_lt (pow_lt_one₀ zero_le hr hi)
    have hv : Labels.six (IsLocalRing.residue A ∘ b)=0 := by
      funext i
      unfold Labels.six
      split
      · exact van 30 (by decide)
      · exact van 27 (by decide)
      · exact van 28 (by decide)
      · exact van 25 (by decide)
      · exact van 26 (by decide)
      · exact van 24 (by decide)
      rfl
    rw [hv] at he
    have e := Boundary.first_infinity _ (pack_fixed 0 (IsLocalRing.residue A ∘ u)) he
    have back := congrArg (Lift.take (A:=ResidueField A)) e
    rw [take_pack] at back
    intro i
    exact (congrFun back i).trans (by simp [Lift.take])
  obtain ⟨u,rep⟩ := (peak_reduction A).force firstWeight (by intro j;fin_cases j <;> decide)
    x small Z hZ outside
  have h4' : u 4=0 := by
    apply A.subtype_injective
    rw [map_zero]
    exact (mul_eq_zero.mp ((rep 4).symm.trans h4)).resolve_left (pow_ne_zero _ hZ)
  let b := fun i=>liftTo A _ (bound i)
  have hb : A.subtype ∘ b=peakRaised m 1 := by
    funext i
    rw [peakRaised,one_pow,one_mul]
    rfl
  have d : IsLocalRing.residue A ∘ b=red A ∘ m := funext (fun i=>(red_of (b i)).symm)
  refine ⟨u,h4',?_⟩
  rw [←d]
  exact peak_scaled_table hm h4 hg jet Z 1 hZ hsmall (mul_one _) b hb u rep

#print axioms peakPacketWeight
#print axioms peakRaised
#print axioms peak_change_scale
#print axioms peak_scaled_table
#print axioms peak_reduction
#print axioms peak_force
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
