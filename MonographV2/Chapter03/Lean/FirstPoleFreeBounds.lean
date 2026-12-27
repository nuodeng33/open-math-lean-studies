import FirstPoleFreePhase
import FirstPoleFreeFirstRead

/-! The first and second columns in the common normalization. Degree twenty-nine bounds the scaled error in the mixed row. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Linear
section
section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}
variable (h : Window A ω T V W L P O t c s r z)
include h

theorem combination_bounded {D : K[X]}
    (g : (parityGrade A.valuation (A.valuation ω)).Good D) :
    A.valuation (combination W D ω)≤1 := by
  have d3 := reads.odd (i:=3) h.ne g (by decide)
  have d5 := reads.odd (i:=5) h.ne g (by decide)
  have d6 := reads.even (i:=6) g (by decide)
  have k := reads.even (i:=2) h.good.w (by decide)
  have l := reads.odd (i:=1) h.ne h.good.w (by decide)
  have p := ((d3.sub (k.mul d5)).sub (l.mul d6)).add ((natural (A:=A) 8).mul d6)
  unfold combination mixedRow
  convert p.1 using 2
  ring

theorem second_combination_bounded [CharZero K] [CharZero (ResidueField A)]
    {N Y : K[X]} (g : (parityGrade A.valuation (A.valuation ω)).Good N)
    (en : N=wbar V W*secondBase V W L-C (secondHead V W)*V)
    (k : A.valuation (t*kCol V W)≤1)
    (b : A.valuation (t*(adjustedH V W/ω))≤1)
    (l : W.coeff 1=3*ω)
    (y : Y.coeff 29=3*V.coeff 5+2*W.coeff 1)
    (ym : A.valuation (t*(Y.coeff 29/ω))≤1) :
    A.valuation (t*combination W N ω)≤1 := by
  have n5 := reads.odd (i:=5) h.ne g (by decide)
  have n6 := reads.even (i:=6) g (by decide)
  have a := reads.even (i:=6) h.good.v0 (by decide)
  have c₀ := reads.even (i:=4) h.good.v0 (by decide)
  have j := reads.even (i:=2) h.good.w (by decide)
  have f := reads.even (i:=0) h.good.w (by decide)
  have eq : t*(lambdaCol V W/ω+8)=t*(Y.coeff 29/ω)/3 := by
    unfold lambdaCol
    rw [y,l]
    field_simp [h.ne]
    ring
  have u : A.valuation (t*(lambdaCol V W/ω+8))≤1 := by
    rw [eq]
    exact (div_nat (reads.of_le ym) 3 (by decide)).1
  have m := (((a.sub j.twice).mul (a.sub j)).add c₀).sub f
  have r := ((reads.of_le u).mul n6).add ((reads.of_le k).mul n5)
  have e : mixedRow W N=lambdaCol V W*N.coeff 6+kCol V W*N.coeff 5+
      adjustedH V W*(kCol V W*(V.coeff 6-W.coeff 2)+V.coeff 4-W.coeff 0) := by
    rw [en]
    exact (second_slots h.oct h.quart L).2
  have v := r.add ((reads.of_le b).mul m)
  unfold combination
  rw [e]
  convert v.1 using 2
  unfold kCol
  ring

#print axioms combination_bounded
#print axioms second_combination_bounded
end
end

section
section
variable {A : ValuationSubring K} [CharZero (ResidueField A)]
variable {T Y V W L P O D M N : K[X]} {t z c s r e u ω : K}
variable {a : ResidueField A}

theorem surviving (ne : ω≠0) (et : A.valuation e<1)
    (gD : (parityGrade A.valuation (A.valuation ω)).Good D)
    (gM : (parityGrade A.valuation (A.valuation ω)).Good M)
    (gN : (parityGrade A.valuation (A.valuation ω)).Good N)
    (bd : A.valuation (combination W D ω)≤1)
    (bn : A.valuation (t*combination W N ω)≤1)
    (aq : reads A (lambdaCol V W/ω) (-8))
    (ak : reads A (t*kCol V W) (-a/8))
    (ah : reads A (t*(adjustedH V W/ω)) (-4*a/3))
    (as₀ : reads A s (-3*a/8)) (ad : reads A (z*r/ω) (-8/3))
    (m6 : reads A (M.coeff 6) a) (m3 : reads A (mixedRow W M/ω) (-8*a)) :
    let R := assemble Y T V W L P O D M N t z c s r e u ω
    reads A R.R (-8/3) ∧ reads A R.m (-3*a/8-a) ∧
      reads A R.b (-7*a/3) ∧ reads A R.c (a/3) ∧ reads A R.a 8 := by
  intro R
  have e0 := reads.of_lt et
  have d5 := reads.odd (i:=5) ne gD (by decide)
  have d6 := reads.even (i:=6) gD (by decide)
  have m5 := reads.odd (i:=5) ne gM (by decide)
  have n5 := reads.odd (i:=5) ne gN (by decide)
  have k := natural (A:=A) 8
  have x := aq.sub ad.twice
  have y := (as₀.sub m6).sub (e0.mul d6)
  have b := (ah.sub ((aq.twice.add k).mul ak)).sub (e0.mul (reads.of_le bn))
  have h := ((((ak.mul ad).sub m3).sub (k.mul m6)).add ((aq.add k).mul as₀)).sub
    (e0.mul (reads.of_le bd))
  have f := ((neg_read aq).sub (e0.mul n5)).sub ((e0.mul e0).mul (m5.add (e0.mul d5)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · change reads A (lambdaCol V W/ω-2*(z*r/ω)) (-8/3)
    convert x using 1
    norm_num
  · change reads A (s-M.coeff 6-e*D.coeff 6) _
    simpa only [zero_mul,sub_zero] using y
  · change reads A (t*(adjustedH V W/ω)-(2*(lambdaCol V W/ω)+8)*(t*kCol V W)-
        e*(t*combination W N ω)) _
    convert b using 1
    ring
  · change reads A (t*kCol V W*(z*r/ω)-mixedRow W M/ω-8*M.coeff 6+
       (lambdaCol V W/ω+8)*s-e*combination W D ω) _
    convert h using 1
    ring
  change reads A (-(lambdaCol V W/ω)-e*(N.coeff 5/ω)-e^2*(M.coeff 5/ω+e*(D.coeff 5/ω))) _
  convert f using 1 <;> ring

#print axioms surviving
end
end

end Linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
