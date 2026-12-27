import FirstPoleLower

/-! The three high rows are linear in each free displacement after the
displayed quadratic terms have been separated. The remaining coefficients
are integral when the quartic slot and the section are integral. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Polynomial
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem row_bounds (T V W L P O : K[X]) (t c s r : K) (two : v 2=1)
    (hT : ∀ i, v (T.coeff i) ≤ 1) (hV : ∀ i, v (V.coeff i) ≤ 1)
    (hW : ∀ i, v (W.coeff i) ≤ 1) (hL : ∀ i, v (L.coeff i) ≤ 1)
    (hP : ∀ i, v (P.coeff i) ≤ 1) (hO : ∀ i, v (O.coeff i) ≤ 1)
    (ht : v t≤1) (pole : 1 < size v s r)
    (rows : let e := P.coeff 11
      0 = O.coeff 11-t*(P.coeff 7-e*V.coeff 4)+s*e*W.coeff 2-c*e+2*s*r ∧
      0 = O.coeff 10-t^2*L.coeff 6+2*c*s+r^2-W.coeff 2*s^2-
        s*(P.coeff 8-T.coeff 9*e)+r*W.coeff 2*e+
        t*(V.coeff 6*P.coeff 8-P.coeff 6+e*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5)) ∧
      0 = O.coeff 9-t^2*L.coeff 5+c*(2*r-V.coeff 6*e)-W.coeff 1*s^2+
        2*V.coeff 6*s*r-s*(P.coeff 7-e*T.coeff 8)-r*P.coeff 8+
        t*(V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
          e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5))+r*e*T.coeff 9) :
    Initial v s r c (W.coeff 2) (W.coeff 1) := by
  let e := P.coeff 11
  have he : v e ≤ 1 := hP _
  let Q := errorBound v s r c
  have le : size v s r ≤ Q := le_max_left _ _
  have one : 1 ≤ Q := pole.le.trans le
  have hs : v s ≤ Q := (le_max_left _ _).trans le
  have hr : v r ≤ Q := (le_max_right _ _).trans le
  have hc : v c ≤ Q := le_max_right _ _
  have lift {a b : K} (ha : v a ≤ Q) (hb : v b ≤ 1) : v (a*b)≤Q := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hb).trans ha
  have sq : v (t^2) ≤ 1 := by rw [map_pow];exact pow_le_one₀ zero_le ht
  obtain ⟨r11,r10,r9⟩ := rows
  have ls : v (s*r) ≤ Q := by
    have eq : 2*(s*r) = t*(P.coeff 7-e*V.coeff 4)-O.coeff 11-s*(e*W.coeff 2)+c*e := by
      dsimp only [e]
      linear_combination -r11
    have bound := v.map_add_le (v.map_sub_le (v.map_sub_le
      ((Six.times_bounded v ht (v.map_sub_le (hP 7) (Six.times_bounded v he (hV 4)))).trans one)
      ((hO 11).trans one)) (lift hs (Six.times_bounded v he (hW 2)))) (lift hc he)
    rw [←eq,map_mul,two,one_mul] at bound
    exact bound
  refine ⟨hW _,hW _,ls,?_,?_⟩
  · have eq : 2*c*s+r^2-W.coeff 2*s^2 =
        t^2*L.coeff 6-O.coeff 10+s*(P.coeff 8-T.coeff 9*e)-r*(W.coeff 2*e)-
        t*(V.coeff 6*P.coeff 8-P.coeff 6+e*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5)) := by
      dsimp only [e]
      linear_combination -r10
    rw [eq]
    refine v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le
      ((Six.times_bounded v sq (hL _)).trans one) ((hO _).trans one))
      (lift hs ?_)) (lift hr ?_)) (lift (ht.trans one) ?_)
    all_goals
      repeat' first | assumption | exact hT _ | exact hV _ | exact hW _ | exact hP _ |
        refine v.map_add_le ?_ ?_ | refine v.map_sub_le ?_ ?_ | refine Six.times_bounded v ?_ ?_
  · have eq : 2*c*r-W.coeff 1*s^2 =
        t^2*L.coeff 5-O.coeff 9+c*(V.coeff 6*e)-(s*r)*(2*V.coeff 6)+
        s*(P.coeff 7-e*T.coeff 8)+r*(P.coeff 8-e*T.coeff 9)-
        t*(V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
          e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)) := by
      dsimp only [e]
      linear_combination -r9
    rw [eq]
    refine v.map_sub_le (v.map_add_le (v.map_add_le (v.map_sub_le (v.map_add_le
      (v.map_sub_le ((Six.times_bounded v sq (hL _)).trans one) ((hO _).trans one))
      (lift hc ?_)) (lift ls (Six.times_bounded v two.le (hV 6)))) (lift hs ?_))
      (lift hr ?_)) (lift (ht.trans one) ?_)
    all_goals
      repeat' first | assumption | exact hT _ | exact hV _ | exact hW _ | exact hP _ |
        refine v.map_add_le ?_ ?_ | refine v.map_sub_le ?_ ?_ | refine Six.times_bounded v ?_ ?_

#print axioms row_bounds
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
