import FirstPoleFreeLayer
import FirstPoleHorizontalBasics
import FirstPoleFreeMultiply
import FirstPoleFreeMore
import FirstPoleHorizontalTermsMap

/-! Read the two triangular odd equations with errors controlled only by the adjusted cubic and the product of the two leading corrections. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear
section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

variable [CharZero K] [CharZero (ResidueField A)]

theorem upper_pair {Y : K[X]}
    (yr : ∀ i : ℕ, i%2=1 → UpperError A ω V W (Y.coeff i/ω))
    (y : Y.coeff 29=3*V.coeff 5+2*W.coeff 1)
    (ee : Y.coeff 23-2*(V.coeff 6+W.coeff 2)*Y.coeff 25=oddCombination V W L P) :
    let d := V.coeff 2-V.coeff 4*W.coeff 2+W.coeff 2^3
    let m := lambdaCol V W
    UpperError A ω V W (P.coeff 11/ω+2*(adjustedJ W L/ω)-
      m/ω*(3*d/4+L.coeff 6/2+5*m^2/256)) := by
  intro d m
  have a := (h.good.v0 6).1
  have c₀ := (h.good.v0 4).1
  have k := (h.good.w 2).1
  have q := (h.good.w 0).1
  have k2 := (natural (A:=A) 2).1
  have k3 := (natural (A:=A) 3).1
  have k4 := (natural (A:=A) 4).1
  have k6 := (natural (A:=A) 6).1
  have k8 := (natural (A:=A) 8).1
  have k15 := (natural (A:=A) 15).1
  have k19 := (natural (A:=A) 19).1
  have k42 := (natural (A:=A) 42).1
  have k50 := (natural (A:=A) 50).1
  have k97 := (natural (A:=A) 97).1
  have bd : A.valuation (hHead (V.coeff 6) (V.coeff 4) (W.coeff 2) (W.coeff 0))≤1 ∧
      A.valuation (bHead (V.coeff 6) (V.coeff 4) (W.coeff 2))≤1 ∧
      A.valuation (ellHead (V.coeff 6) (V.coeff 4) (W.coeff 2) (W.coeff 0))≤1 := by
    unfold hHead bHead ellHead
    refine ⟨?_,?_,?_⟩
    repeat' first
      | assumption
      | refine A.valuation.map_add_le ?_ ?_
      | refine A.valuation.map_sub_le ?_ ?_
      | refine Six.times_bounded A.valuation ?_ ?_
      | rw [A.valuation.map_neg]
      | rw [map_pow];refine pow_le_one₀ zero_le ?_
  have v := (coefficients h).okjY
  have vt : A.valuation (2*(V.coeff 6+W.coeff 2))≤1 :=
    (reads.of_le (A.valuation.map_add_le a k)).twice.1
  obtain ⟨b,l⟩ := entries_controlled h yr y
  unfold UpperError at b l yr ⊢
  have h₀ := Controlled.left A (adjustedH V W/ω) (kCol V W*(m/ω))
  have f := ((yr 23 (by decide)).sub ((yr 25 (by decide)).times vt)).nat_mul 256
  have f₁ := (h₀.mul bd.1).nat_mul 256
  have f₂ := (yr 29 (by decide)).mul v
  have f₃ := ((b.mul bd.2.1).add (l.mul bd.2.2)).nat_mul 256
  have z := ((f.sub f₁).sub f₂).sub f₃
  have den : A.valuation (256:K)=1 := val_unit (natural (A:=A) 256) (by norm_num)
  refine Controlled.cancel ?_ den
  rw [y] at z
  have e := pair_projection ee
  dsimp only [jProjection] at e
  convert z using 1
  unfold d m
  norm_num
  linear_combination -e/ω

#print axioms upper_pair
end


section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

variable [CharZero K] [CharZero (ResidueField A)]

theorem upper_seventh {Y : K[X]}
    (yr : ∀ i : ℕ, i%2=1 → UpperError A ω V W (Y.coeff i/ω))
    (y : Y.coeff 29=3*V.coeff 5+2*W.coeff 1)
    (g : L.coeff 5=ω)
    (ee : yChannel Y V W L=highRemainder V W L+highBase V W L-512*L.coeff 5*L.coeff 6-
      768*adjustedN V P) :
    let m := lambdaCol V W
    let k := W.coeff 2
    let j := W.coeff 0
    let b := L.coeff 2-k*L.coeff 4
    UpperError A ω V W (adjustedN V P/ω+2*L.coeff 6/3-
      m/ω*(b+(k^2-j)*L.coeff 6)/4-m^2*(5*(m/ω)*(-V.coeff 4+2*j+k^2)/256+3/32)) := by
  intro m k j b
  have u := high_error h yr y
  have f := channel_error (coefficients h) yr (h.good.v0 6).1 (h.good.w 2).1
  unfold UpperError at u f ⊢
  have den : A.valuation (768:K)=1 := val_unit (natural (A:=A) 768) (by norm_num)
  refine Controlled.cancel ?_ den
  unfold highBase at ee
  dsimp only at ee
  rw [g] at ee
  convert u.sub f using 1
  unfold b k j m
  linear_combination ee/ω-(512*L.coeff 6-72*(lambdaCol V W)^2)*div_self h.ne

#print axioms upper_seventh
end


section
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
theorem actual_targets (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ω : K) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    ∀ i : ℕ, i%2=1 → UpperError A ω V W (Y.coeff i/ω) := by
  intro w Y T V W
  have yu := label_unit hc x
  have gy := target_grade A.valuation (A.valuation (parameter K)) hc x le_rfl
  have hy : Centered Y 32 := AffineB.F_top _
  exact target_controlled (parameter_ne K) yu gy (leading_equations hy w).2.2 ω

theorem original_high (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ω : K) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let m := lambdaCol V W
    let k := W.coeff 2
    let j := W.coeff 0
    let d := V.coeff 2-V.coeff 4*k+k^3
    let b := L.coeff 2-k*L.coeff 4
    Window A ω T V W L P (Y%ₘT) w.t w.c w.s w.r w.t⁻¹ →
    L.coeff 5=ω →
    Y.coeff 25=coefficientOne V W L ∧
    UpperError A ω V W (P.coeff 11/ω+2*(adjustedJ W L/ω)-
      m/ω*(3*d/4+L.coeff 6/2+5*m^2/256)) ∧
    UpperError A ω V W (adjustedN V P/ω+2*L.coeff 6/3-
      m/ω*(b+(k^2-j)*L.coeff 6)/4-m^2*(5*(m/ω)*(-V.coeff 4+2*j+k^2)/256+3/32)) := by
  let : CharZero (ResidueField A) := residual_charZero hc
  intro w Y T V W L P m k j d b h g
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have y : Y.coeff 29=3*V.coeff 5+2*W.coeff 1 := (top_three hy ok.cent).2.2.2.2.2
  have p9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [ok.P9,ok.P11,mul_assoc]
  have hp : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ok.cent)
  have ho : (Y%ₘT).natDegree≤11 := Nat.le_of_lt_succ
    (rem_bound ok.cent.monic ok.cent.degree (by decide))
  have eo := high_combination ok.cent h.oct h.quart h.deg hp ho h.div (v_decompose Y T)
  obtain ⟨t₁,t₂⟩ := upper_slots ok.cent h.oct h.quart h.deg hp ho h.div (v_decompose Y T)
    ok.P10 p9
  have v := actual_targets hc x ω
  exact ⟨t₁,upper_pair h v y eo,upper_seventh h v y g t₂⟩

#print axioms actual_targets
#print axioms original_high
end

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail

/-! Low odd entries of the two quotient coefficients. Their values follow directly from the original divisions and the twenty-fifth target entry. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4900000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear
section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

variable [CharZero (ResidueField A)]

theorem original_low {Y : K[X]}
    (y : Y.coeff 25=coefficientOne V W L)
    (eq : view A ω Y 25=0) (yg : (parityGrade A.valuation (A.valuation ω)).Good Y)
    (b : view A ω V 5=0) (l : view A ω W 1=0)
    (h₀ : directionH (view A ω V) (view A ω W)=0) (g : L.coeff 5=ω) :
    reads A (V.coeff 1/ω) (-2/3) := by
  have bb := reads.odd (i:=5) h.ne h.good.v0 (by decide)
  have ll := reads.odd (i:=1) h.ne h.good.w (by decide)
  have hh := h.h_read
  have yy := reads.odd (i:=25) h.ne yg (by decide)
  rw [b] at bb
  rw [l] at ll
  rw [h₀] at hh
  rw [eq] at yy
  have ok := coefficients h
  have f := bb.mul (reads.of_le ok.okvB)
  have m := ll.mul (reads.of_le ok.okvL)
  have r := hh.mul (reads.of_le ok.okvH)
  have n := reads.odd (i:=1) h.ne h.good.v0 (by decide)
  have p := (((f.add m).add r).add (read_unit h.ne A).twice).add (triple n)
  have k := Point.compare_read yy p (by
    rw [y,coefficientOne,g]
    ring)
  refine ⟨n.1,?_⟩
  have a := n.2
  linear_combination a-k/3

theorem fifth_secondary {N : K[X]}
    (en : N=wbar V W*secondBase V W L-C (secondHead V W)*V)
    (b : view A ω V 5=0) (l : view A ω W 1=0)
    (h₀ : directionH (view A ω V) (view A ω W)=0) (g : L.coeff 5=ω)
    (t : reads A (V.coeff 1/ω) (-2/3)) :
    reads A (N.coeff 5/ω) (5/3) := by
  let R := secondBase V W L
  obtain ⟨_,d4⟩ := base_degree h.oct h.quart L
  have p : R.coeff 1=(V.coeff 5-W.coeff 1)*W.coeff 0-V.coeff 1+L.coeff 5 := by
    unfold R secondBase
    rw [coeff_add,coeff_sub,wbar,add_mul,add_mul,firstQuot]
    simp only [mul_assoc,coeff_add,coeff_C_mul]
    norm_num [coeff_X_pow_mul',coeff_X_mul,coeff_C,coeff_X_pow,coeff_X]
  have q : R.coeff 3= -adjustedH V W := by
    unfold R
    rw [secondBase,coeff_add,coeff_eq_zero_above (first_degree W L) (by decide : 2<3),
      add_zero,coeff_sub,coeff_action_three]
    unfold adjustedH
    ring
  have e : N.coeff 5=R.coeff 1+(V.coeff 6-W.coeff 2)*R.coeff 3-W.coeff 1*secondHead V W := by
    change N=wbar V W*R-C (secondHead V W)*V at en
    rw [en,coeff_sub,coeff_C_mul,coeff_action (i:=5) V W R (by decide)]
    change R.coeff 1+(V.coeff 6-W.coeff 2)*R.coeff 3+(V.coeff 5-W.coeff 1)*R.coeff 4-_=_
    rw [show R.coeff 4=secondHead V W from d4]
    ring
  have bb := reads.odd (i:=5) h.ne h.good.v0 (by decide)
  have ll := reads.odd (i:=1) h.ne h.good.w (by decide)
  have hh := h.h_read
  rw [b] at bb
  rw [l] at ll
  rw [h₀] at hh
  have a := reads.even (i:=6) h.good.v0 (by decide)
  have c₀ := reads.even (i:=4) h.good.v0 (by decide)
  have k := reads.even (i:=2) h.good.w (by decide)
  have m := reads.even (i:=0) h.good.w (by decide)
  have u := ((((bb.sub ll).mul m).sub t).add (read_unit h.ne A)).sub ((a.sub k).mul hh)
  have j := u.sub (ll.mul ((m.add ((a.sub k).mul k)).sub c₀))
  apply carry j
  · rw [e,p,q,g]
    unfold secondHead
    ring
  ring

#print axioms original_low
#print axioms fifth_secondary
end

end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
