import FirstPoleWideScale

/-! Once the quotient of the squared quartic shift by the quadratic shift is integral, the ninth coefficient supplies one more power of the latter. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}
variable {T V W L P O : K[X]} {t c s r : K}

theorem Top.better_slope (rows : Top T V W L P O t c s r)
    (a : Integral v u T V W L P O)
    (two : v 2=1) (hs : 1<v s) (hc : v c≤v s)
    (ht : v t≤v s) (sq : v (t^2)≤v s) : v (s*W.coeff 1)≤u := by
  have hr := rows.first_odd a two hs ht hc
  obtain ⟨hT,hV,hW,hL,hP,hO⟩ := a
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
  obtain ⟨_,_,h9⟩ := rows
  apply divide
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
    (v.map_add_le (v.map_sub_le (lift ((hO 9).2 (by decide))) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact sc sq ((hL 5).2 (by decide))
  · exact sc hc (v.map_sub_le (sm two.le hr) (sm (hV 6).1 he))
  · exact sc le_rfl (sm (Six.times_bounded v two.le (hV 6).1) hr)
  · exact sc le_rfl (v.map_sub_le ((hP 7).2 (by decide)) (ms he (hT 8).1))
  · exact lift (ms hr (hP 8).1)
  · exact sc ht hlo
  · exact lift (ms hr (Six.times_bounded v (hP 11).1 (hT 9).1))

#print axioms Top.better_slope
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
