import FirstPeakOcticJetVerticalLines
import FirstPeakOcticJetReciprocalLimit
import FirstPeakOcticPairedWallRegular

/-! Transfer the three quotient relations at the pole and the affine c-coefficients of the low rows. Only the zero and unit values of c are needed. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open InverseX Residual.Paired
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {y : K[X]} {w : RowInput K}

def root (y : K[X]) (w : RowInput K) := η y w/3

theorem recover (hy : Centered y 32) (w : RowInput K) : root y w=w.x*hOf y (T3 y w) := by
  unfold root η
  linear_combination -(w.x/3)*read_prefix hy w

theorem upper (m : Model v y w) (nx : w.x≠0) (i : Fin 11) (hi : i=1 ∨ i=2) :
    expressed y (shift w 0) (root y w) w.x⁻¹ (ratio w) i=0 := by
  have h := read_expressed (w:=shift w 0) m.center
    (show w.x⁻¹*(shift w 0).x=1 from inv_mul_cancel₀ nx)
    (show root y w=(shift w 0).x*hOf y (T3 y (shift w 0)) from recover m.center w)
    (show ratio w=(w.x⁻¹)^3*(shift w 0).u from rfl) i (by omega)
  rw [h,high_zero m i (by omega),mul_zero]

theorem lower (m : Model v y w) (nx : w.x≠0) (nc : w.c≠0) (i : Fin 11) (hi : 4≤ i.val) :
    expressed y (shift w 1) (root y w) w.x⁻¹ 0 i+
      (w.c⁻¹-1)*expressed y (shift w 0) (root y w) w.x⁻¹ 0 i=0 := by
  have low (j : K) : expressed y (shift w j) (root y w) w.x⁻¹ 0 i=
      row y (Jet.atU (shift w j) 0) i.val := by
    let a := Jet.atU (shift w j) 0
    have e := read_expressed (w:=a) m.center
      (show w.x⁻¹*a.x=1 from inv_mul_cancel₀ nx)
      (show root y w=a.x*hOf y (T3 y a) from recover m.center w)
      (show (0:K)=(w.x⁻¹)^3*a.u from (mul_zero _).symm) i (by omega)
    rw [ite_eq_right (by omega),one_mul] at e
    exact e
  rw [low,low]
  exact change_low m nc i hi

theorem high_pair (v : Valuation K Γ) (q : Paired.Point K) (y : K[X]) (w : RowInput K)
    (p z J k : K) (a b : Γ)
    (h : ∀ i : Fin 11, i=1 ∨ i=2 → expressed y w p z k i=0)
    (r : ∀ s : K, v s≤1 → ∀ i : Fin 11, i≠0 →
      v (54*expressed y w p z s i-flux q z J s 1 i)<InverseX.size a b i) :
    ∃ u d : K, v u≤1 ∧ v d≤1 ∧ (v u=1 ∨ v d=1) ∧
      ∀ i : Fin 11, i=1 ∨ i=2 → v (flux q z J u d i)<InverseX.size a b i := by
  rcases le_or_gt (v k) 1 with l|l
  · refine ⟨k,1,l,(map_one _).le,.inr (map_one _),?_⟩
    intro i hi
    have e := r k l i (by omega)
    rw [h i hi,mul_zero,zero_sub,v.map_neg] at e
    exact e
  have inv : v k⁻¹≤1 := by rw [map_inv₀];exact (inv_lt_one_of_one_lt₀ l).le
  refine ⟨1,k⁻¹,(map_one _).le,inv,.inl (map_one _),?_⟩
  intro i hi
  have zero : v 0≤1 := by rw [map_zero];exact zero_le
  have e := r 0 zero i (by omega)
  have f : i=1 ∨ i=2 ∨ i=3 := by omega
  rw [InverseX.combine q z J k⁻¹ i f]
  exact interpolate inv (InverseX.line y w p z k (v.pos_iff.mp (zero_lt_one.trans l)) i f (h i hi))
    e (r 1 (map_one _).le i (by omega))

#print axioms recover
#print axioms upper
#print axioms lower
#print axioms high_pair
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Pull back the normalized errors first along the two samples of c and then through the reciprocal u/x³ chart. The normalized input has c = x = u = 0. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace PoleC
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open InverseX Residual.Paired
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b : K}

def basePoint (y : K[X]) (w : RowInput K) (a b : K) :=
  chart y {w with x:=0,u:=0,c:=0} a b

variable (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (z : Basis A y w ρ a b)
    (m : Model A.valuation y w) (hd : w.d=1)
    (ht : A.valuation w.t≤1) (pole : 1<A.valuation w.x)

include hc source z m hd ht pole
theorem samples (j : K) (hj : A.valuation j≤1) (k : K) (hk : A.valuation k≤1)
    (i : Fin 11) (hi : i≠0) :
    let q := principal (bare y (shift w j))
    let v := A.valuation
    v (54*expressed y (shift w j) (root y w) w.x⁻¹ k i-
        flux q w.x⁻¹ (η y w) k 1 i)<InverseX.size (v a) (v b) i := by
  have z' : Basis A y (shift w j) ρ a b := ⟨z.powers,z.sizes,z.ea,z.eb,z.ef,z.eg,z.es,z.er⟩
  have inv : A.valuation w.x⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ pole
  have h := (transport hc source z m.center hd pole (congrFun m.solve 0)).1
  have t := transfer hc z' m.center hd ht hj h hk inv.le i hi
  have eq : path y (shift w j) (η y w) w.x⁻¹=y := at_target y w
    (A.valuation.pos_iff.mp (zero_lt_one.trans pole))
  rw [eq] at t
  exact t

theorem reciprocal_high :
    let v := A.valuation
    let q := basePoint y w a b
    ∃ u d, v u≤1 ∧ v d≤1 ∧ (v u=1 ∨ v d=1) ∧
      ∀ i : Fin 11, i=1 ∨ i=2 → v (flux q w.x⁻¹ (η y w/(a*b)) u d i)<1 := by
  let v := A.valuation
  let q := principal (bare y (shift w 0))
  let a0 := v.pos_iff.mp z.sizes.up
  let b0 := v.pos_iff.mp z.sizes.vp
  have x0 := v.pos_iff.mp (zero_lt_one.trans pole)
  have lo : v 0≤1 := by rw [map_zero];exact zero_le
  obtain ⟨u,d,s,l,h,e⟩ := high_pair v q y (shift w 0) (root y w) w.x⁻¹ (η y w)
    (ratio w) (v a) (v b) (upper m x0) (samples hc source z m hd ht pole 0 lo)
  refine ⟨u,d,s,l,h,?_⟩
  intro i hi
  have r := e i hi
  rw [shrink q _ _ _ _ a0 b0,←factor_size] at r
  change v (flux (normalized {q with x:=0,u:=0} a b) _ _ _ _ i)<1
  rw [omit_coordinates]
  exact InverseX.strict r

theorem reciprocal_low (cp : 1<A.valuation w.c) (i : Fin 11) (hi : 4≤ i.val) :
    let v := A.valuation
    let q := basePoint y w a b
    let j := η y w/(a*b)
    v (flux (Paired.atC q 1) w.x⁻¹ j 0 1 i+
         (w.c⁻¹-1)*flux (Paired.atC q 0) w.x⁻¹ j 0 1 i)<1 := by
  let v := A.valuation
  let q (r : K) := principal (bare y (shift w r))
  have lo : v 0≤1 := by rw [map_zero];exact zero_le
  have hi0 : i≠0 := by omega
  have inv : v w.c⁻¹≤1 := by rw [map_inv₀];exact (inv_lt_one_of_one_lt₀ cp).le
  have e := lower m (v.pos_iff.mp (zero_lt_one.trans pole))
    (v.pos_iff.mp (zero_lt_one.trans cp)) i hi
  have h : 54*expressed y (shift w 1) (root y w) w.x⁻¹ 0 i+
      (w.c⁻¹-1)*(54*expressed y (shift w 0) (root y w) w.x⁻¹ 0 i)=0 := by
    linear_combination 54*e
  have r := Paired.interpolate inv h (samples hc source z m hd ht pole 0 lo 0 lo i hi0)
    (samples hc source z m hd ht pole 1 (map_one _).le 0 lo i hi0)
  have f (t : K) : flux (q t) w.x⁻¹ (η y w) 0 1 i=
      Paired.factor a b i * flux (Paired.atC (basePoint y w a b) t) w.x⁻¹
        (η y w/(a*b)) 0 1 i := by
    rw [shrink (q t) _ _ _ _ (v.pos_iff.mp z.sizes.up) (v.pos_iff.mp z.sizes.vp)]
    apply congrArg (Paired.factor a b i * ·)
    exact (omit_coordinates (q t) 0 0 _ _ _ _ a b i).symm
  change v (flux (q 1) w.x⁻¹ (η y w) 0 1 i+
    (w.c⁻¹-1)*flux (q 0) w.x⁻¹ (η y w) 0 1 i)<InverseX.size (v a) (v b) i at r
  rw [f,f,mul_left_comm (w.c⁻¹-1),←mul_add,←factor_size] at r
  exact InverseX.strict r

#print axioms samples
#print axioms reciprocal_high
#print axioms reciprocal_low
end PoleC
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
