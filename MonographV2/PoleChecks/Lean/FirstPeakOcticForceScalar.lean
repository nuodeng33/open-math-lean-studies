import FirstPeakOcticForceEstimate
import FirstPeakOcticForceQuadratic
import FirstPeakOcticParity

/-! A bound from the seventh equation alone. The scaling of the two remainders depends on the input directions, independently of all four low displacements. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 66000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y0 : K[X]} {w : RowInput K} {ρ t o : K}
    (hc : CenteredAtZero A.valuation)
include hc

theorem cubic_bound (hb : A.valuation (oddHead Y0 w)≤A.valuation o)
    (hy : A.valuation (Y0.coeff 29)≤A.valuation o) :
    A.valuation (valueC Y0 w)≤A.valuation o^3 := by
  let v := A.valuation
  have n7 : v 7=1 := by simpa using hc.integer_unit 7 (by decide)
  have n16 : v 16=1 := by simpa using hc.integer_unit 16 (by decide)
  have n20 : v 20=1 := by simpa using hc.integer_unit 20 (by decide)
  have n64 : v 64=1 := by simpa using hc.integer_unit 64 (by decide)
  unfold valueC
  apply v.map_add_le
  · apply v.map_add_le
    · rw [map_mul,map_pow,v.map_neg,n20,one_mul]
      exact pow_le_pow_left₀ zero_le hb _
    rw [map_div₀,map_mul,map_mul,n7,n16,div_one,one_mul,map_pow,pow_succ' (v o) 2]
    exact mul_le_mul hb (pow_le_pow_left₀ zero_le hy _) zero_le zero_le
  rw [map_div₀,map_mul,map_pow,n7,n64,div_one,one_mul]
  exact pow_le_pow_left₀ zero_le hy _

theorem compare (model : Model A.valuation Y0 w) (hd : w.d=1)
    (h : Powers A Y0 ρ) (ht : A.valuation ρ^2≤A.valuation t)
    (ho : A.valuation (Y0.coeff 29)≤A.valuation o)
    (a0 : A.valuation (evenHead Y0 w)≤A.valuation t)
    (b0 : A.valuation (oddHead Y0 w)≤A.valuation o)
    (f0 : A.valuation w.f≤A.valuation t) (g0 : A.valuation w.g≤A.valuation o)
    (ot : A.valuation o≤A.valuation t) (ts : A.valuation t≤1)
    (sz : A.valuation (w.x^2+6*w.x+6)=max 1 (A.valuation w.x)^2) :
    let v := A.valuation
    v (signal Y0)≤max (max (v (evenHead Y0 w)*v (oddHead Y0 w)) (v w.f*v w.g))
      (max (v o^3) (v t^3*v o)) := by
  let v := A.valuation
  let B := max (max (v (evenHead Y0 w)*v (oddHead Y0 w)) (v w.f*v w.g))
    (max (v o^3) (v t^3*v o))
  let T := max 1 (v w.x)
  have n2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have n4 : v 4=1 := by simpa using hc.integer_unit 4 (by decide)
  have n6 : v 6=1 := by simpa using hc.integer_unit 6 (by decide)
  have n120 : v 120=1 := by simpa using hc.integer_unit 120 (by decide)
  have one : 1≤T := le_max_left _ _
  have tq : T≤T^2 := by rw [sq];exact le_mul_of_one_le_right zero_le one
  have times {a y : K} (s : v a≤T) (b : v y≤B) : v (a*y)≤T^2*B := by
    rw [map_mul];exact mul_le_mul (s.trans tq) b zero_le zero_le
  have po := (v.pos_iff.mpr h.positive).trans_le ho
  have tn := v.pos_iff.mp (po.trans_le ot)
  have eq := equation model.center hd tn (v.pos_iff.mp po) (congrFun model.solve 0)
  have e (m : Bool) : v (error (word Y0 w t o) m)≤B :=
    (remainder hc tn (controlled h ht ho a0 b0 f0 g0 ot ts) m).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have upper : v (valueH Y0 w)≤B := by
    apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le one) 2)
    rw [mul_comm (T^2) (v (valueH Y0 w))]
    change v (valueH Y0 w)*T^2≤T^2*B
    have comb : v (valueH Y0 w)*T^2=v (valueH Y0 w*(w.x^2+6*w.x+6)) := by rw [map_mul,sz]
    rw [comb,eq]
    apply v.map_add_le
    · apply v.map_add_le
      · exact v.map_add_le (times (n6.trans_le one) (e false))
          (times (by rw [map_mul,n6,one_mul];exact le_max_right _ _) (e true))
      have lin : v (6*(2+w.x))≤T := by
        rw [map_mul,n6,one_mul]
        exact v.map_add_le (n2.trans_le one) (le_max_right _ _)
      exact times lin ((cubic_bound hc b0 ho).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
    rw [mul_assoc (4:K)]
    exact times (n4.trans_le one) (by
      rw [map_mul]
      exact (le_max_right _ _).trans (le_max_left _ _))
  change v (signal Y0)≤B
  rw [show signal Y0=valueH Y0 w-120*evenHead Y0 w*oddHead Y0 w by unfold valueH;ring]
  exact v.map_sub_le upper (by
    rw [map_mul,map_mul,n120,one_mul]
    exact (le_max_left _ _).trans (le_max_left _ _))

#print axioms cubic_bound
#print axioms compare
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force

/-! The signed forcing bound at the octic unit reduces to two companion scales. It allows the linear or quadratic displacement to be arbitrarily large. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 66000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

def bound (R U V : Γ) := max U (max (V^2) (R^6))

theorem combine {R W U V δ ω : Γ} (hr : 0<R) (r : R<1) (u : U≤1) (v : V≤1)
    (w : W≤R^3) (p : 0<W) (o : ω=max W V) (t : δ=max (R^2) (max U ω))
    (k : W*R^2≤max (U*V) (max (ω^3) (δ^3*ω))) :
    let S := bound R U V
    W*R^2≤S*max V (W*S^2) := by
  let S := bound R U V
  let D := S*max V (W*S^2)
  have a : U≤S := le_max_left _ _
  have b : V^2≤S := (le_max_left _ _).trans (le_max_right _ _)
  have c : R^6≤S := (le_max_right _ _).trans (le_max_right _ _)
  have d : S*V≤D := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
  have e : S^3*W≤D := by
    rw [show S^3*W=S*(W*S^2) by rw [pow_succ' S 2,mul_assoc,mul_comm (S^2)]]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le
  have f : R^6*W<W*R^2 := by
    rw [mul_comm (R^6),show R^6=R^2*R^4 from pow_add R 2 4]
    exact mul_lt_mul_of_pos_left
      (mul_lt_of_lt_one_right (pow_pos hr 2) (pow_lt_one₀ zero_le r (by decide))) p
  have g : W^3<W*R^2 := by
    rw [show W^3=W^2*W from pow_succ W 2]
    exact (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ zero_le w 2).trans_eq (show (R^3)^2=R^6 from (pow_mul R 3 2).symm)) zero_le).trans_lt f
  have m : V^3≤D := by rw [show V^3=V^2*V from pow_succ V 2];exact (mul_le_mul_of_nonneg_right b zero_le).trans d
  change W*R^2≤D
  rcases le_max_iff.mp k with z|z
  · exact z.trans ((mul_le_mul_of_nonneg_right a zero_le).trans d)
  rcases le_max_iff.mp z with z|z
  · rw [o] at z
    rcases le_total V W with q|q
    · rw [max_eq_left q] at z
      exact False.elim (g.not_ge z)
    rw [max_eq_right q] at z
    exact z.trans m
  rw [t] at z
  have e' : U^3≤U := (pow_le_pow_of_le_one zero_le u (by decide : 1≤3)).trans (pow_one _).le
  have g' : V^3≤V^2 := pow_le_pow_of_le_one zero_le v (by decide)
  rcases le_total W V with q|q
  · rw [o,max_eq_right q] at z
    have low : max (R^2) (max U V)^3≤S := by
      rcases le_total (max U V) (R^2) with h|h
      · rw [max_eq_left h,←pow_mul]
        exact c
      rw [max_eq_right h]
      rcases le_total V U with l|l
      · rw [max_eq_left l];exact e'.trans a
      rw [max_eq_right l];exact g'.trans b
    exact z.trans ((mul_le_mul_of_nonneg_right low zero_le).trans d)
  rw [o,max_eq_left q] at z
  have ww : W≤R^2 := w.trans (pow_le_pow_of_le_one zero_le r.le (by decide))
  rw [max_left_comm (R^2) U W,max_eq_left ww] at z
  rcases le_total U (R^2) with l|l
  · rw [max_eq_right l,←pow_mul] at z
    exact False.elim (f.not_ge z)
  rw [max_eq_left l] at z
  exact z.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le a 3) zero_le).trans e)

theorem monotone {R W U V U' V' : Γ} (a : U≤U') (b : V≤V') :
    bound R U V*max V (W*bound R U V^2)≤bound R U' V'*max V' (W*bound R U' V'^2) := by
  have e : bound R U V≤bound R U' V' :=
    max_le_max a (max_le_max (pow_le_pow_left₀ zero_le b _) le_rfl)
  exact mul_le_mul e (max_le_max b (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ zero_le e 2) zero_le)) zero_le zero_le

#print axioms combine
#print axioms monotone
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
