import FirstPeakOcticJetVerticalLines
import FirstPeakOcticPairCancel
import FirstPeakOcticPairedTransverse
import FirstPeakOcticJetReciprocalPolynomial

/-! Compensated combinations of the actual equations vanish at the paired center and on the original solution. The seventh correction uses the two immediately preceding identities. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

def scaled (w : RowInput R) (a b : R) (l : Velocity R) (z : R) : RowInput R :=
  {w with x:=z*l.x,u:=2*w.t+z*l.u,s:=z*l.s*a,r:=z*l.r*b}

variable [Nontrivial R] [Nontrivial S]
def line (y : R[X]) (w : RowInput R) (c : R) (i : Fin 11) :=
  adjusted (y.coeff 30) (y.coeff 29) (rows y {w with c:=c}) i.val

def coupled (y : R[X]) (w : RowInput R) (h : R) (i : Fin 6) :=
  line y w 1 (lower i)-line y w 0 (lower i)+h*line y w 0 (lower i)+pairedRow (line y w 0) i

omit [Nontrivial S] in
theorem line_map (φ : R →ₐ[ℚ] S) {y : R[X]} (hy : Centered y 32)
    (w : RowInput R) (c : R) (i : Fin 11) :
    φ (line y w c i)=line (y.map φ.toRingHom) (mapInput φ w) (φ c) i := by
  rw [line,line,adjust_map,rows_map φ hy,coeff_map,coeff_map]
  rfl

omit [Nontrivial S] in
theorem coupled_map (φ : R →ₐ[ℚ] S) {y : R[X]} (hy : Centered y 32)
    (w : RowInput R) (h : R) (i : Fin 6) :
    φ (coupled y w h i)=coupled (y.map φ.toRingHom) (mapInput φ w) (φ h) i := by
  unfold coupled pairedRow
  split <;> simp only [map_add,map_sub,map_mul,map_one,map_zero,line_map φ hy]

variable {y : R[X]} {w : RowInput R}
theorem coupled_paired (hy : Centered y 32) (x : w.x=0) (u : w.u=2*w.t)
    (s : w.s=0) (r : w.r=0) (i : Fin 6) : coupled y w 0 i=0 := by
  have raw0 (j : ℕ) (hj : 8≤j) :
      (secRsub y {w with c:=1}).coeff j-(secRsub y {w with c:=0}).coeff j=0 := by
    have e := paired_shift hy x u s r j (by omega)
    rw [coeff_eq_zero_of_natDegree_lt ((secS_bound hy _).trans_le hj),add_zero] at e
    exact e
  have h5 : rows y {w with c:=1} 5-rows y {w with c:=0} 5=0 := raw0 10 (by decide)
  have h6 : rows y {w with c:=1} 6-rows y {w with c:=0} 6=0 := raw0 9 (by decide)
  have h7 : rows y {w with c:=1} 7-rows y {w with c:=0} 7+rows y {w with c:=0} 0=0 :=
    paired_shift hy x u s r 7 (by decide)
  rw [coupled,zero_mul,add_zero]
  fin_cases i
  · exact (add_zero _).trans (raw0 11 (by decide))
  · exact (add_zero _).trans h5
  · exact (add_zero _).trans h6
  · change line y w 1 7-line y w 0 7+line y w 0 0=0
    norm_num [line,adjusted]
    linear_combination h7-(algebraMap ℚ R (1/4))*(y.coeff 29*h5+y.coeff 30*h6)
  · exact paired_shift hy x u s r 6 (by decide)
  · exact paired_shift hy x u s r 5 (by decide)

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {W : RowInput K}
theorem coupled_solution (m : Model v Y W) (p : W.c≠0) (i : Fin 6) :
    coupled Y W W.c⁻¹ i=0 := by
  have h : line Y W 1 (lower i)+(W.c⁻¹-1)*line Y W 0 (lower i)=0 :=
    triangular (Y.coeff 30) (Y.coeff 29) (W.c⁻¹-1) (rows Y (shift W 1))
      (rows Y (shift W 0)) (equalities m p)
      (lower i) (by simp [lower])
  have u : pairedRow (line Y W 0) i=0 := by
    unfold pairedRow
    split
    · exact high_zero m (upper i) (by change i.val-3<4; omega)
    rfl
  rw [coupled,u]
  linear_combination h

#print axioms line_map
#print axioms coupled_map
#print axioms coupled_paired
#print axioms coupled_solution
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The two polynomials used for the transverse limit. The first uses the full original division, the second the principal expression with all its higher powers of the test parameter. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K : Type} [Field K] [CharZero K] {y : K[X]}

def exactPoly (y : K[X]) (w : RowInput K) (a b : K) (l : Velocity K) (i : Fin 6) : K[X] :=
  let L : Velocity K[X] := ⟨C l.x,C l.u,C l.d,C l.s,C l.r⟩
  C (54/Paired.factor a b (lower i))*coupled (y.map C)
    (scaled (mapInput (rat C) w) (C a) (C b) L X) (X*C l.d) i

def mainPoly (q : Point K) (l : Velocity K) (i : Fin 6) : K[X] :=
  jump (InverseX.extendPoint q) ⟨C l.x,C l.u,C l.d,C l.s,C l.r⟩ X i

theorem exact_eval (hy : Centered y 32) (w : RowInput K) (a b : K)
    (l : Velocity K) (i : Fin 6) (z : K) :
    (exactPoly y w a b l i).eval z=
      54/Paired.factor a b (lower i)*coupled y (scaled w a b l z) (z*l.d) i := by
  let f := evalRingHom z
  let g := rat f
  let L : Velocity K[X] := ⟨C l.x,C l.u,C l.d,C l.s,C l.r⟩
  let W := scaled (mapInput (rat C) w) (C a) (C b) L X
  have e (x : K) : f (C x)=x := eval_C
  have t : f X=z := eval_X
  have eq : f.comp C=RingHom.id K := RingHom.ext fun x => e x
  have s : mapInput g W=scaled w a b l z := by
    simp only [W,L,mapInput,scaled,map_add,map_mul,map_ofNat,g,rat,AlgHom.coe_mk,e,t]
  have k := coupled_map g (actual_centered_map C hy) W (X*C l.d) i
  change f (coupled (y.map C) W (X*C l.d) i)=
    coupled ((y.map C).map f) (mapInput g W) (f (X*C l.d)) i at k
  rw [map_map,eq,map_id,s,map_mul,t,e] at k
  change f (C (54/Paired.factor a b (lower i))*coupled (y.map C) W (X*C l.d) i)=_
  rw [map_mul,e,k]

omit [CharZero K] in
theorem main_eval (q : Point K) (l : Velocity K) (i : Fin 6) (z : K) :
    (mainPoly q l i).eval z=jump q l z i := by
  let f := evalRingHom z
  have e (x : K) : f (C x)=x := eval_C
  have t : f X=z := eval_X
  change f (jump (InverseX.extendPoint q) ⟨C l.x,C l.u,C l.d,C l.s,C l.r⟩ X i)=_
  rw [jump_map,t]
  simp only [Paired.move,Paired.transport,InverseX.extendPoint,e]

theorem exact_zero (hy : Centered y 32) (w : RowInput K) (a b : K)
    (l : Velocity K) (i : Fin 6) : (exactPoly y w a b l i).eval 0=0 := by
  rw [exact_eval hy,zero_mul,coupled_paired hy (by simp [scaled]) (by simp [scaled])
    (by simp [scaled]) (by simp [scaled]),mul_zero]

theorem pairing (y : K[X]) (w : RowInput K) (a b : K) (z : K) (i : Fin 6) :
    54/Paired.factor a b (lower i)*coupled y w z i=
      54*(line y w 1 (lower i)/Paired.factor a b (lower i)-
        line y w 0 (lower i)/Paired.factor a b (lower i)+
        z*(line y w 0 (lower i)/Paired.factor a b (lower i))+
        pairedRow (fun j => line y w 0 j/Paired.factor a b j) i) := by
  have e : pairedRow (fun j => line y w 0 j/Paired.factor a b j) i=
      pairedRow (line y w 0) i/Paired.factor a b (lower i) := by
    fin_cases i
    · exact (zero_div _).symm
    · exact (zero_div _).symm
    · exact (zero_div _).symm
    · rfl
    · rfl
    · rfl
  rw [e,coupled]
  ring

#print axioms exact_eval
#print axioms main_eval
#print axioms exact_zero
#print axioms pairing
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
