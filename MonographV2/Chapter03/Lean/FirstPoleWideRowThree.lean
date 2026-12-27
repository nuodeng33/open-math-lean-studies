import FirstPoleWideCounts
import FirstPoleWideRatio
import FirstPoleWideOriginal
import SecondOriginalHConstant
import FirstPoleAxisRowFormula

/-! The weight-five combination detects the target scale. A larger odd direction forces the exact homogeneous linear and quadratic relations. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4350000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section

variable {A : ValuationSubring K}

theorem natural (n : ℕ) : reads A (n:K) (n:ResidueField A) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero]
    exact ⟨(map_zero _).le.trans zero_le,red_zero _⟩
  | succ n ih =>
    have y : reads A (1:K) 1 := ⟨(map_one _).le,red_one _⟩
    rw [Nat.cast_succ,Nat.cast_succ]
    exact ih.add y

theorem mixed_label_ne {E : Type} [Field E] [CharZero E]
    {y : Fin 31 → E} (hy : AlgebraicIndependent ℚ y) :
    8*y 27-7*y 30*y 29≠0 := by
  intro h
  let p : MvPolynomial (Fin 31) ℚ :=
    8*MvPolynomial.X 27-7*MvPolynomial.X 30*MvPolynomial.X 29
  have k : p=0 := hy.eq_zero_of_aeval_eq_zero p (by
    simpa only [p,map_sub,map_mul,map_ofNat,MvPolynomial.aeval_X] using h)
  have u := congrArg (MvPolynomial.eval (fun _ : Fin 31 => (1:ℚ))) k
  norm_num [p] at u

variable [CharZero K]

theorem leading_equations {Y : K[X]} (hy : Centered Y 32) (w : RowInput K) :
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    Y.coeff 30=3*V.coeff 6+2*W.coeff 2 ∧
    Y.coeff 29=3*V.coeff 5+2*W.coeff 1 ∧
    24*hOf Y T-15*(V.coeff 6-2*W.coeff 2)*(V.coeff 5-2*W.coeff 1)=
      8*Y.coeff 27-7*Y.coeff 30*Y.coeff 29 := by
  intro T V W
  obtain ⟨a,b,c,d,e⟩ := actual_second_H_constant hy w
  dsimp only [V,W,T]
  rw [a,b,c,d]
  refine ⟨by ring,by ring,?_⟩
  linear_combination 8*e

theorem leading_read {Y : K[X]} (hy : Centered Y 32) (w : RowInput K)
    {ω : K} (hn : ω≠0)
    (a : (parityGrade A.valuation (A.valuation ω)).Good (vOf Y (sectionT Y w)))
    (b : (parityGrade A.valuation (A.valuation ω)).Good (wOf Y (sectionT Y w))) :
    let T := sectionT Y w
    let v := view A ω (vOf Y T)
    let k := view A ω (wOf Y T)
    reads A (Y.coeff 30) (3*v 6+2*k 2) ∧
    reads A (Y.coeff 29/ω) (3*v 5+2*k 1) ∧
    reads A ((8*Y.coeff 27-7*Y.coeff 30*Y.coeff 29)/ω)
      (24*directionH v k-15*firstK v k*directionL v k) := by
  intro T v k
  have u := reads.even (i:=6) a (by decide)
  have i := reads.even (i:=2) b (by decide)
  have j := reads.odd (i:=5) hn a (by decide)
  have l := reads.odd (i:=1) hn b (by decide)
  obtain ⟨a0,b0,e⟩ := leading_equations hy w
  refine ⟨?_,?_,?_⟩
  · rw [a0]
    exact (triple u).add i.twice
  · rw [b0,add_div,mul_div_assoc,mul_div_assoc (2:K)]
    exact (triple j).add l.twice
  have t := Tangent.theta_data hn a b
  have n := (natural (A:=A) 24).mul t
  have q := ((natural (A:=A) 15).mul (u.sub i.twice)).mul (j.sub l.twice)
  rw [←e,sub_div,mul_div_assoc (24:K),mul_div_assoc (15*_),sub_div,mul_div_assoc (2:K)]
  exact n.sub q

#print axioms mixed_label_ne
#print axioms leading_equations
#print axioms leading_read
end

section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}


theorem upper_labels [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    {ω : K} (hn : ω≠0) (hw : A.valuation ω=oddScale A.valuation x) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let v := view A ω (vOf Y T)
    let k := view A ω (wOf Y T)
    let d := 24*directionH v k-15*firstK v k*directionL v k
    (ω=parameter K → d≠0) ∧
    (A.valuation (parameter K)<A.valuation ω → d=0 ∧ 3*v 5+2*k 1=0) := by
  intro w Y T v k d
  have hy : Centered Y 32 := AffineB.F_top _
  obtain ⟨_,_,v0,_,w0,_,_⟩ := scaled_divisions hc x ht
  rw [←hw] at v0 w0
  obtain ⟨a,b,l⟩ := leading_read hy w hn v0 w0
  change reads A ((8*Y.coeff 27-7*Y.coeff 30*Y.coeff 29)/ω) d at l
  have ta := (natural (A:=A) 8)
  have tb := (natural (A:=A) 7)
  have y0 := target_grade A.valuation (A.valuation (parameter K)) hc x le_rfl
  have tau := parameter_ne K
  constructor
  · intro u
    have h27 := reads.odd (i:=27) tau y0 (by decide)
    have h29 := reads.odd (i:=29) tau y0 (by decide)
    have h30 := reads.even (i:=30) y0 (by decide)
    change reads A (Y.coeff 27/parameter K) (view A (parameter K) Y 27) at h27
    change reads A (Y.coeff 29/parameter K) (view A (parameter K) Y 29) at h29
    change reads A (Y.coeff 30) (view A (parameter K) Y 30) at h30
    have r := ((ta.mul h27).sub ((tb.mul h30).mul h29)).2
    rw [show view A (parameter K) Y 27=red A (constants K 27) from target_readout A x 27,
        show view A (parameter K) Y 29=red A (constants K 29) from target_readout A x 29,
        show view A (parameter K) Y 30=red A (constants K 30) from target_readout A x 30] at r
    have ll := l.2
    rw [u,sub_div,mul_div_assoc,mul_div_assoc (7*_)] at ll
    exact ll.symm.trans_ne (r.trans_ne (mixed_label_ne (residual_labels hc)))
  intro m
  have tiny (i : ℕ) (hi : i%2=1) : reads A (Y.coeff i/ω) 0 := by
    apply reads.of_lt
    rw [map_div₀]
    exact (div_lt_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn))).mpr
      (((y0 i).2 hi).trans_lt m)
  have e := ((ta.mul (tiny 27 (by decide))).sub ((tb.mul a).mul (tiny 29 (by decide)))).2
  simp only [mul_zero,sub_zero] at e
  have ll := l.2
  rw [sub_div,mul_div_assoc,mul_div_assoc (7*_)] at ll
  exact ⟨ll.symm.trans e,b.2.symm.trans (tiny 29 (by decide)).2⟩

#print axioms upper_labels
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
