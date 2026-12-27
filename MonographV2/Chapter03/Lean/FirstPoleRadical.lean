import FirstPoleSpin
import FirstPoleFinite

/-! Identify the common odd scale from the actual last factor alone.
An arbitrary integral replacement of its constant term is permitted. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 20000

variable {K : Type} [Field K] [CharZero K]

def freeFactor (z : AffineB.Labels K) (d : K) : K[X] :=
  let w := origInput z
  let Y := AffineB.F z
  dFactor (sectionT Y w) (secW Y w) w.t d w.s w.r

theorem freeFactor_center (z : AffineB.Labels K) (d : K) :
    Centered (freeFactor z d) 12 :=
  dFactor_center (section_center _ _) (w_top (AffineB.F_top z) (section_center _ _)) _ _ _ _

theorem freeFactor_actual (z : AffineB.Labels K) :
    freeFactor z (origInput z).c = AffineB.twelfth z := (original_factors z).2

theorem freeFactor_sub (z : AffineB.Labels K) (d c : K) :
    freeFactor z d - freeFactor z c=C (d-c) := by
  unfold freeFactor dFactor
  dsimp only
  rw [map_sub]
  ring

variable [Algebra PencilField K] {A : ValuationSubring K}

theorem freeFactor_good (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    {d : K} (hd : A.valuation d≤1) :
    (parityGrade A.valuation (freeScale A.valuation x)).Good (freeFactor x.val d) := by
  let w := origInput x.val
  let g := parityGrade A.valuation (freeScale A.valuation x)
  obtain ⟨_,t0,_,_,w0,_,_⟩ := scaled_divisions hc x ht
  have b : oddScale A.valuation x≤freeScale A.valuation x := le_max_left _ _
  have t : g.pure 0 w.t := ⟨h4,fun h => False.elim (by omega)⟩
  obtain ⟨s,r⟩ := low_displacement_integral hc x ht h4
  have s1 : g.pure 2 w.s := ⟨s,fun h => False.elim (by omega)⟩
  have r1 : g.pure 1 w.r := ⟨r,fun _ => le_max_right _ _⟩
  have d1 : g.pure 0 d := ⟨hd,fun h => False.elim (by omega)⟩
  have rX : g.Good (C w.r*X) := by simpa only [pow_one] using g.mono r1
  exact g.good_add (g.good_add (g.good_add
    (g.good_add (stretch_grade b t0) (g.good_mul (g.constant t) (stretch_grade b w0)))
    (g.mono s1)) rX) (g.constant d1)

theorem freeFactor_minimal {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {ν : Valuation K Γ} (hc : CenteredAtZero ν)
    (x : AffineB.Fiber (target K dst₁)) {d : K}
    {u : Γ}
    (hu : ν (parameter K)≤u)
    (hD : (parityGrade ν u).Good (freeFactor x.val d)) :
    freeScale ν x≤u := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let L := lOf Y T
  let D := freeFactor x.val d
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hw : Centered W 4 := w_top hy ok.cent
  have he : Centered D 12 := freeFactor_center x.val d
  have y := target_grade ν u hc x hu
  obtain ⟨v0,p0,_,l0⟩ := finite_high_graded_div (parityGrade ν u) hy he y hD
  obtain ⟨hv,_,_,hl,h11,_,h9⟩ := gauge_shift hy ok.cent ok.L7 w.t d w.s w.r
  change vOf Y D=V-C (2*w.t) at hv
  change (pOf Y D).coeff 11=P.coeff 11 at h11
  change (pOf Y D).coeff 9=P.coeff 9-2*w.r at h9
  change (lOf Y D).coeff 5=L.coeff 5 at hl
  have hb : D.coeff 9=w.b := by
    change (T+C w.t*W+C w.s*X^2+C w.r*X+C d).coeff 9=_
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
      coeff_eq_zero_above hw.degree.le (by decide : 4<9),show T.coeff 9=w.b from ok.b]
    norm_num
  have b := (hD 9).2 (by decide)
  have l := (l0 5).2 (by decide)
  have e := (p0 11).2 (by decide)
  change ν (D.coeff 9)≤u at b
  change ν ((pOf Y D).coeff 11)≤u at e
  change ν ((lOf Y D).coeff 5)≤u at l
  rw [hb] at b
  rw [hl,show L.coeff 5=w.g from ok.L5] at l
  rw [h11] at e
  have vg : ν (V.coeff 6)≤1 := by
    have f : ν ((vOf Y D).coeff 6)≤1 := (v0 6).1
    rw [hv,coeff_sub,coeff_C,ite_eq_right (by decide),sub_zero] at f
    exact f
  have pp : ν (P.coeff 9)≤u := by
    rw [show P.coeff 9=V.coeff 6*P.coeff 11 by
      change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
      rw [ok.P9,ok.P11,mul_assoc],map_mul]
    exact (mul_le_of_le_one_left zero_le vg).trans e
  have pe : ν ((pOf Y D).coeff 9)≤u := (p0 9).2 (by decide)
  have result := ν.map_sub_le pp pe
  have two : ν 2=1 := by simpa using hc.integer_unit 2 (by decide)
  rw [h9,sub_sub_cancel,map_mul,two,one_mul] at result
  exact max_le (max_le (max_le hu b) (max_le l e)) result

#print axioms freeFactor_good
#print axioms freeFactor_minimal
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
