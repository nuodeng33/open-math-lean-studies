import FirstPeakScalar

/-! Scaled upper rows before bounding the constant shift. The squared linear displacement is retained. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] {A : ValuationSubring K} {w : RowInput K} {z : K}

structure Lens (A : ValuationSubring K) (w : RowInput K) (z : K) : Prop where
  nz : z≠0
  small : A.valuation z<1
  t : A.valuation (z*w.t)≤1
  s : A.valuation (z*w.s)≤1
  r : A.valuation (z*w.r)≤1

structure Upper (A : ValuationSubring K) (w : RowInput K) (z a k l p : K) : Prop where
  ten : reads A (2*(z*w.c)*(z*w.s))
    (red A (z*w.t)^2*red A w.f+red A k*red A (z*w.s)^2-red A (z*w.r)^2)
  nine : reads A ((z*w.c)*(2*(z*w.r)-z*a*p))
    (red A (z*w.t)^2*red A w.g+red A l*red A (z*w.s)^2-
      2*red A a*red A (z*w.s)*red A (z*w.r))
  eleven : reads A (z^2*w.c*p) (2*red A (z*w.s)*red A (z*w.r))

theorem topTen (z t c s r f k a b p y : K)
    (e : 0=a-t^2*f+2*c*s+r^2-k*s^2-s*b+r*k*p+t*y) :
    2*(z*c)*(z*s)=(z*t)^2*f+k*(z*s)^2-(z*r)^2-z*(z*a-(z*s)*b+(z*r)*k*p+(z*t)*y) := by
  linear_combination -z^2*e

theorem topNine (z t c s r g a p l o b d y f : K)
    (e : 0=o-t^2*g+c*(2*r-a*p)-l*s^2+2*a*s*r-s*b-r*d+t*y+r*p*f) :
    (z*c)*(2*(z*r)-z*a*p)=(z*t)^2*g+l*(z*s)^2-2*a*(z*s)*(z*r)-
      z*(z*o-(z*s)*b-(z*r)*d+(z*t)*y+(z*r)*p*f) := by
  linear_combination -z^2*e

theorem topEleven (z t c s r p o b k : K)
    (e : 0=o-t*b+s*p*k-c*p+2*s*r) :
    z^2*c*p=2*(z*s)*(z*r)+z*(z*o-(z*t)*b+(z*s)*p*k) := by
  linear_combination z^2*e

variable [CharZero K] [Algebra PencilField K] {Y : K[X]} (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (m : Lens A w z)
include h hc m

theorem upper :
    let T := sectionT Y w
    let W := wOf Y T
    Upper A w z ((vOf Y T).coeff 6) (W.coeff 2) (W.coeff 1) (entry Y w) := by
  let v := A.valuation
  let T := sectionT Y w
  let W := wOf Y T
  let L := lOf Y T
  let V := vOf Y T
  let P := pOf Y T
  let O := Y%ₘT
  let p := P.coeff 11
  let k := W.coeff 2
  let l := W.coeff 1
  let a := V.coeff 6
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    rw [show P.coeff 9=_ from ok.P9,show P.coeff 11=_ from ok.P11,mul_assoc]
  obtain ⟨u,e,j,_⟩ := SecondPole.three_low_slots h.center ok.cent ok.L7 ok.P10 h9
    w.t w.c w.s w.r
  have zero (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9) :
      (Y%ₘdFactor T W w.t w.c w.s w.r).coeff i=0 := h.high_zero i hi
  rw [zero 11 (by decide)] at u
  rw [zero 10 (by decide),ok.L6] at e
  rw [zero 9 (by decide),ok.L5] at j
  obtain ⟨hT,hV,hW,_,hP,hO⟩ := h.all_integral hc
  have ak : v k≤1 := hW 2
  have al : v l≤1 := hW 1
  have aa : v a≤1 := hV 6
  have ap : v p≤1 := hP 11
  have at' := m.t
  have as' := m.s
  have ar := m.r
  have az := m.small.le
  have small {x : K} (hx : A.valuation x≤1) : reads A (z*x) 0 :=
    reads.of_lt (Six.small_times _ m.small hx)
  have t := reads.of_le m.t
  have s := reads.of_le m.s
  have r := reads.of_le m.r
  have t2 : reads A ((z*w.t)^2) (red A (z*w.t)^2) := by rw [sq,sq];exact t.mul t
  have s2 : reads A ((z*w.s)^2) (red A (z*w.s)^2) := by rw [sq,sq];exact s.mul s
  have r2 : reads A ((z*w.r)^2) (red A (z*w.r)^2) := by rw [sq,sq];exact r.mul r
  let e10 := z*O.coeff 10-(z*w.s)*(P.coeff 8-T.coeff 9*p)+(z*w.r)*k*p+
    (z*w.t)*(a*P.coeff 8-P.coeff 6+p*(T.coeff 7-l*a-T.coeff 10*V.coeff 5))
  let e9 := z*O.coeff 9-(z*w.s)*(P.coeff 7-p*T.coeff 8)-(z*w.r)*P.coeff 8+
    (z*w.t)*(V.coeff 5*P.coeff 8-P.coeff 5-k*P.coeff 7+
      p*(T.coeff 6-W.coeff 0*a-T.coeff 9*V.coeff 5))+(z*w.r)*p*T.coeff 9
  let e11 := z*O.coeff 11-(z*w.t)*(P.coeff 7-p*V.coeff 4)+(z*w.s)*p*k
  have mul {x y : K} (e : v x≤1) (q : v y≤1) : v (x*y)≤1 := Six.times_bounded v e q
  have s10 : v e10≤1 :=
    v.map_add_le (v.map_add_le (v.map_sub_le (mul az (hO 10))
      (mul as' (v.map_sub_le (hP 8) (mul (hT 9) ap)))) (mul (mul ar ak) ap))
      (mul at' (v.map_add_le (v.map_sub_le (mul aa (hP 8)) (hP 6))
        (mul ap (v.map_sub_le (v.map_sub_le (hT 7) (mul al aa)) (mul (hT 10) (hV 5))))))
  have s9 : v e9≤1 :=
    v.map_add_le (v.map_add_le (v.map_sub_le (v.map_sub_le (mul az (hO 9))
      (mul as' (v.map_sub_le (hP 7) (mul ap (hT 8))))) (mul ar (hP 8)))
      (mul at' (v.map_add_le (v.map_sub_le (v.map_sub_le (mul (hV 5) (hP 8)) (hP 5))
        (mul ak (hP 7))) (mul ap (v.map_sub_le (v.map_sub_le (hT 6) (mul (hW 0) aa))
          (mul (hT 9) (hV 5))))))) (mul (mul ar ap) (hT 9))
  have s11 : v e11≤1 :=
    v.map_add_le (v.map_sub_le (mul az (hO 11))
      (mul at' (v.map_sub_le (hP 7) (mul ap (hV 4))))) (mul (mul as' ap) ak)
  constructor
  · have b := (((t2.mul (reads.of_le h.f)).add ((reads.of_le ak).mul s2)).sub r2).sub (small s10)
    rw [sub_zero] at b
    rw [show 2*(z*w.c)*(z*w.s)=(z*w.t)^2*w.f+k*(z*w.s)^2-(z*w.r)^2-z*e10 by
      exact topTen z _ _ _ _ _ _ _ _ _ _ e]
    exact b
  · have b := (((t2.mul (reads.of_le h.g)).add ((reads.of_le al).mul s2)).sub
      (((reads.of_le aa).twice.mul s).mul r)).sub (small s9)
    rw [sub_zero] at b
    have eq : (z*w.c)*(2*(z*w.r)-z*a*p)=(z*w.t)^2*w.g+l*(z*w.s)^2-
        2*a*(z*w.s)*(z*w.r)-z*e9 := by
      exact topNine z _ _ _ _ _ _ _ _ _ _ _ _ _ j
    change reads A ((z*w.c)*(2*(z*w.r)-z*a*p)) _
    rw [eq]
    exact b
  · have b := (s.twice.mul r).add (small s11)
    rw [add_zero] at b
    have eq : z^2*w.c*p=2*(z*w.s)*(z*w.r)+z*e11 := by
      exact topEleven z _ _ _ _ _ _ _ _ u
    change reads A (z^2*w.c*p) _
    rw [eq]
    exact b

#print axioms upper
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

