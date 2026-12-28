import FirstPeakOcticJetDepthFace

/-! The cubic section perturbation changes the quotient by an exact multiple of the fixed octic and a remainder of degree at most two. After projection only the product of the perturbation with the quartic can survive. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K}

def neutral (w : RowInput K) := {w with t:=0,c:=0,s:=0,r:=0,u:=0}
def section0 (y : K[X]) (w : RowInput K) := sectionT y {w with x:=0}

theorem quotient_change (hy : Centered y 32) (w : RowInput K) :
    let T := sectionT y w
    let Z := section0 y w
    let e := C (-half (entry y w))*X^3
    ∃ r : K[X], r.natDegree≤2 ∧ y /ₘ T=y /ₘ Z-e*secV y w+r := by
  let T := sectionT y w
  let Z := section0 y w
  let e := C (-half (entry y w))*X^3
  let V := secV y w
  obtain ⟨h,v,_⟩ := zero_section_shifts hy w
  have p : entry y w=w.x*hOf y Z := (sectionT_ok hy w).P11.trans (congrArg (w.x*·) h)
  have t : T=Z+e := by
    rw [show T=sectionT y w from rfl,actual_original_x_section hy]
    unfold e
    rw [p,map_neg,neg_mul,sub_eq_add_neg]
    rfl
  have hz : Centered Z 12 := section_center _ _
  let r := pOf y T-pOf y Z+2*e*V
  have f : V=vOf y Z := v
  have b : r.natDegree≤2 := by
    unfold r
    rw [t,f]
    exact cubic_remainder_bound hy hz (monomial_bound _ _)
  have m : pOf y T+T*V=y /ₘ T := modByMonic_add_div _ _
  have n : pOf y Z+Z*V=y /ₘ Z := by rw [f];exact modByMonic_add_div _ _
  refine ⟨r,b,?_⟩
  change y /ₘ T=y /ₘ Z-e*V+r
  rw [←m,←n]
  unfold r
  linear_combination V*t

theorem projected_change (hy : Centered y 32) (w : RowInput K) (i : ℕ)
    (hi : i=6 ∨ i=5 ∨ i=3) :
    let Z := section0 y w
    let V := vOf y Z
    let U := wbar V (wOf y Z)
    (secS y (neutral w)).coeff i=((y /ₘ Z) %ₘ (V-C w.x*U)).coeff i+
      half (entry y w)*w.x*U.coeff (i-3) := by
  intro Z V U
  let D := V-C w.x*U
  let E := C (-half (entry y w))*X^3
  have h := zero_section_shifts hy w
  have f : secV y w=V := h.2.1
  have t : secW y w=wOf y Z := h.2.2.1
  have d : secC y (neutral w)=D := by
    change secV y w-(C w.x*wbar (secV y w) (secW y w)+C 0)=D
    rw [f,t,map_zero,add_zero]
  have q : secQuot y (neutral w)=y /ₘ sectionT y w := by
    change y /ₘ (sectionT y w+C 0*secW y w+C 0*X^2+C 0*X+C 0)=_
    simp
  have hu : Centered U 4 := wbar_top _ _
  have hd : Centered D 8 := by rw [←d];exact secC_center hy _
  obtain ⟨r,b,rq⟩ := quotient_change hy w
  have k : (y /ₘ sectionT y w) %ₘ D=((y /ₘ Z)+r-E*C w.x*U) %ₘ D := by
    apply modByMonic_eq_of_dvd_sub hd.monic
    refine ⟨-E,?_⟩
    change y /ₘ sectionT y w=y /ₘ Z-E*secV y w+r at rq
    rw [rq,f]
    unfold D
    ring
  have deg : (E*C w.x*U).natDegree≤7 := by
    have e : E.natDegree≤3 := monomial_bound _ _
    have u := hu.degree.le
    compute_degree!
    exact Nat.add_le_add e u
  have dr : r %ₘ D=r := (modByMonic_eq_self_iff hd.monic).mpr
    (degree_lt_of_bound b hd.monic hd.degree (by decide))
  have de : (E*C w.x*U) %ₘ D=E*C w.x*U := (modByMonic_eq_self_iff hd.monic).mpr
    (degree_lt_of_bound deg hd.monic hd.degree (by decide))
  rw [secS,q,d,k,sub_modByMonic,add_modByMonic,dr,de,coeff_sub,coeff_add,
    coeff_eq_zero_above b (by omega),add_zero]
  rw [show E*C w.x*U=C (-half (entry y w)*w.x)*(X^3*U) by unfold E;rw [map_mul];ring,
    coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),neg_mul,neg_mul,sub_neg_eq_add]

#print axioms quotient_change
#print axioms projected_change
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The exact cubic at the neutral section for each of the three quotient slots. The full term involving the mixed coefficient flows into the quadratic, independently of u. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K]

structure Cubic (K : Type) where
  c0 : K
  c1 : K
  c2 : K
  c3 : K

def Cubic.eval (p : Cubic K) (x : K) := p.c0+x*(p.c1+x*(p.c2+x*p.c3))
def Cubic.divide (p : Cubic K) (d : K) : Cubic K := ⟨p.c0/d,p.c1/d,p.c2/d,p.c3/d⟩
def Cubic.sub (p q : Cubic K) (s : K) : Cubic K :=
  ⟨p.c0-s*q.c0,p.c1-s*q.c1,p.c2-s*q.c2,p.c3-s*q.c3⟩

omit [CharZero K] in
theorem Cubic.eval_divide (p : Cubic K) (x d : K) : (p.divide d).eval x=p.eval x/d := by
  unfold divide eval
  ring

omit [CharZero K] in
theorem Cubic.eval_sub (p q : Cubic K) (s x : K) :
    (p.sub q s).eval x=p.eval x-s*q.eval x := by
  unfold sub eval
  ring

def poly (y : K[X]) (w : RowInput K) (i : ℕ) : Cubic K :=
  let T := section0 y w
  let V := vOf y T
  let U := wbar V (wOf y T)
  let Q := y /ₘ T
  ⟨(shiftR0 Q V).coeff i,(shiftR1 Q V U).coeff i-shiftLin w.s w.r U i,
   (shiftR2 Q V U).coeff i+Force.valueH y w*U.coeff (i-3)/6,(shiftR3 Q V U).coeff i⟩

theorem shape {y : K[X]} (hy : Centered y 32) (w : RowInput K) (i : ℕ)
    (hi : i=6 ∨ i=5 ∨ i=3) :
    (secS y w).coeff i=(poly y w i).eval w.x+
      ((lOf y (sectionT y w)).coeff i-(if i=3 then entry y w else 0))*w.u := by
  let T := section0 y w
  let V := vOf y T
  let U := wbar V (wOf y T)
  let Q := y /ₘ T
  have t : Centered T 12 := section_center _ _
  have q : Centered Q 20 := div_centered hy t (by decide) (by decide)
  have v : Centered V 8 := v_top hy t
  have u : Centered U 4 := wbar_top _ _
  have j := zero_section_shifts hy w
  have f : vOf y (sectionT y w)=V := j.2.1
  have k : wOf y (sectionT y w)=wOf y T := j.2.2.1
  have e : half (entry y w)=w.x*Force.valueH y w/6 := by
    have n : entry y w=w.x*hOf y (T3 y w) := by
      rw [entry,(sectionT_ok hy w).P11,section_h hy]
    rw [n,←InverseX.read_prefix hy w]
    linear_combination two_half (w.x*hOf y (T3 y w))/2
  have a := cubic_shift hy w i hi
  dsimp only at a
  change (secS y w).coeff i=(secS y (neutral w)).coeff i+
    ((lOf y (sectionT y w)).coeff i-(if i=3 then entry y w else 0))*w.u-
    w.x*shiftLin w.s w.r (wbar (vOf y (sectionT y w)) (wOf y (sectionT y w))) i at a
  have p := projected_change hy w i hi
  change (secS y (neutral w)).coeff i=(Q %ₘ (V-C w.x*U)).coeff i+
    half (entry y w)*w.x*U.coeff (i-3) at p
  rw [a,f,k,p,e,variable_octic_high q.degree.le v u w.x i (by omega)]
  dsimp only [poly,Cubic.eval,T,Q,U,V]
  ring

#print axioms Cubic.eval_divide
#print axioms Cubic.eval_sub
#print axioms shape
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Normalize the sixth and third quotient slots, using the same triangular correction as the mixed remainder row. The coefficient of the free quotient constant is retained. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K} {a b : K}

def sixth (y : K[X]) (w : RowInput K) (a : K) := (poly y w 6).divide a
def thirdLine (y : K[X]) (w : RowInput K) (a b : K) :=
  (((poly y w 3).sub (poly y w 6) (y.coeff 29/8)).sub (poly y w 5)
    (y.coeff 30/8)).divide (a*b)

theorem upper (a b : K) (hy : Centered y 32) (w : RowInput K) :
    (secS y w).coeff 6/a=(sixth y w a).eval w.x+w.f/a*w.u ∧
    InverseX.row y w 3/(a*b)=(thirdLine y w a b).eval w.x+
      ((lOf y (sectionT y w)).coeff 3-entry y w-
        (y.coeff 29*w.f+y.coeff 30*w.g)/8)/(a*b)*w.u := by
  have o := sectionT_ok hy w
  have p := shape hy w 6 (by decide)
  have q := shape hy w 5 (by decide)
  have r := shape hy w 3 (by decide)
  rw [o.L6,ite_eq_right (by decide),sub_zero] at p
  rw [o.L5,ite_eq_right (by decide),sub_zero] at q
  rw [ite_eq_left rfl] at r
  constructor
  · rw [p,sixth,Cubic.eval_divide];ring
  change ((secS y w).coeff 3-algebraMap ℚ K (1/8)*
    (y.coeff 29*(secS y w).coeff 6+y.coeff 30*(secS y w).coeff 5))/(a*b)=_
  rw [p,q,r,thirdLine,Cubic.eval_divide,Cubic.eval_sub,Cubic.eval_sub]
  norm_num
  ring

theorem solution {A : ValuationSubring K} {ρ x : K} (D : Data A y w ρ a b x) :
    (sixth y w a).eval w.x+(w.f/a)*w.u=0 ∧
    (thirdLine y w a b).eval w.x+(core y w a b-η y w/2)/(a*b)*w.u=0 := by
  have g := slots D.model.center D.even D.odd
  obtain ⟨e,m⟩ := upper a b D.model.center w
  have p : (secS y w).coeff 6=0 := congrFun D.model.solve 1
  rw [p,zero_div] at e
  have z : InverseX.row y w 3=0 := by
    rw [InverseX.row,D.model.solve]
    exact adjust_zero _ _ _ (fun _ => rfl) 3
  rw [z,zero_div,g.l3] at m
  exact ⟨e.symm,m.symm⟩

def trialX (w : RowInput K) (z : K) := {w with x:=z,t:=0,c:=0,u:=0}
theorem sampled (hy : Centered y 32) (w : RowInput K) (a b z : K) :
    InverseX.row y (trialX w z) 1/a=(sixth y w a).eval z ∧
      InverseX.row y (trialX w z) 3/(a*b)=(thirdLine y w a b).eval z := by
  obtain ⟨r,s⟩ := upper a b hy (trialX w z)
  rw [show (trialX w z).u=0 from rfl,mul_zero,add_zero] at r s
  exact ⟨r,s⟩

#print axioms upper
#print axioms solution
#print axioms sampled
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
