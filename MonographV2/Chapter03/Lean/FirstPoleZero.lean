import FirstPoleHigher
import FirstPoleDisplaced

/-! At the maximal odd scale, the low linear displacement stays bounded
and the first coefficient of the quartic quotient is smaller by a factor s. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Polynomial OrderedB BRowBridge StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 21000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) (u : Γ)

theorem odd_pivots (T V W L P O : K[X]) (t c s r : K)
    (hT : (parityGrade v u).Good T) (hV : (parityGrade v u).Good V)
    (hW : (parityGrade v u).Good W) (hL : (parityGrade v u).Good L)
    (hP : (parityGrade v u).Good P) (hO : (parityGrade v u).Good O)
    (hs : 1 < v s) (hc : v c ≤ v s) (ht : v t ≤ 1) (two : v 2=1)
    (rows : let e := P.coeff 11
      0 = O.coeff 11-t*(P.coeff 7-e*V.coeff 4)+s*e*W.coeff 2-c*e+2*s*r ∧
      0 = O.coeff 10-t^2*L.coeff 6+2*c*s+r^2-W.coeff 2*s^2-
        s*(P.coeff 8-T.coeff 9*e)+r*W.coeff 2*e+
        t*(V.coeff 6*P.coeff 8-P.coeff 6+e*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5)) ∧
      0 = O.coeff 9-t^2*L.coeff 5+c*(2*r-V.coeff 6*e)-W.coeff 1*s^2+
        2*V.coeff 6*s*r-s*(P.coeff 7-e*T.coeff 8)-r*P.coeff 8+
        t*(V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
          e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5))+r*e*T.coeff 9) :
    v r ≤ u ∧ v (s*W.coeff 1) ≤ u := by
  let e := P.coeff 11
  have he : v e ≤ u := (hP 11).2 (by decide)
  have hsp := zero_lt_one.trans hs
  have sm {a b : K} (ha : v a≤1) (hb : v b≤u) : v (a*b)≤u := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le ha).trans hb
  have ms {a b : K} (ha : v a≤u) (hb : v b≤1) : v (a*b)≤u := by
    rw [mul_comm]
    exact sm hb ha
  have lift {a : K} (ha : v a≤u) : v a ≤ v s*u :=
    ha.trans (le_mul_of_one_le_left zero_le hs.le)
  have sc {a b : K} (ha : v a≤v s) (hb : v b≤u) : v (a*b)≤v s*u := by
    rw [map_mul]
    exact mul_le_mul ha hb zero_le zero_le
  have divide {a : K} (ha : v (s*a)≤v s*u) : v a≤u := by
    rw [map_mul] at ha
    exact (mul_le_mul_iff_right₀ hsp).mp ha
  obtain ⟨h11,_,h9⟩ := rows
  have hr : v r≤u := by
    have eq : 2*(s*r)=t*(P.coeff 7-e*V.coeff 4)-O.coeff 11-s*(e*W.coeff 2)+c*e := by
      dsimp only [e]
      linear_combination -h11
    have bound : v (2*(s*r)) ≤ v s*u := by
      rw [eq]
      exact v.map_add_le (v.map_sub_le (lift (v.map_sub_le
        (sm ht (v.map_sub_le ((hP 7).2 (by decide)) (ms he (hV 4).1)))
        ((hO 11).2 (by decide)))) (sc le_rfl (ms he (hW 2).1))) (sc hc he)
    rw [map_mul,two,one_mul] at bound
    exact divide bound
  refine ⟨hr,divide ?_⟩
  have eq : s*(s*W.coeff 1) =
      O.coeff 9-t^2*L.coeff 5+c*(2*r-V.coeff 6*e)+s*((2*V.coeff 6)*r)-
      s*(P.coeff 7-e*T.coeff 8)-r*P.coeff 8+
      t*(V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5))+r*(e*T.coeff 9) := by
    dsimp only [e]
    linear_combination h9
  have hlo : v (V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)) ≤ u := by
    exact v.map_add_le (v.map_sub_le (v.map_sub_le
      (ms ((hV 5).2 (by decide)) (hP 8).1) ((hP 5).2 (by decide)))
      (sm (hW 2).1 ((hP 7).2 (by decide))))
      (ms he (v.map_sub_le (v.map_sub_le (hT 6).1
        (Six.times_bounded v (hW 0).1 (hV 6).1)) (Six.times_bounded v (hT 9).1 (hV 5).1)))
  rw [eq]
  refine v.map_add_le (v.map_add_le (v.map_sub_le (v.map_sub_le (v.map_add_le
    (v.map_add_le (lift (v.map_sub_le ((hO 9).2 (by decide)) ?_)) ?_) ?_) ?_) ?_) ?_) ?_
  · exact sm (by rw [map_pow]; exact pow_le_one₀ zero_le ht) ((hL 5).2 (by decide))
  · exact sc hc (v.map_sub_le (sm two.le hr) (sm (hV 6).1 he))
  · exact sc le_rfl (sm (Six.times_bounded v two.le (hV 6).1) hr)
  · exact sc le_rfl (v.map_sub_le ((hP 7).2 (by decide)) (ms he (hT 8).1))
  · exact lift (ms hr (hP 8).1)
  · exact lift (sm ht hlo)
  · exact lift (ms hr (Six.times_bounded v (hP 11).1 (hT 9).1))

#print axioms odd_pivots
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
