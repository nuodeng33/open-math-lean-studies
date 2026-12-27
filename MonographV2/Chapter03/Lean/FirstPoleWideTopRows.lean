import FirstPoleWideScale
import FirstPoleDirection

/-! Use the three scalar rows to strengthen the estimates on the two independent lower coefficients. The exact tenth equation retains the square of the linear term. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable {T V W L P O : K[X]} {t c s r : K}

variable {A : ValuationSubring K} {τ : K}

theorem Top.center (rows : Top T V W L P O t c s r)
    (a : Integral A.valuation (A.valuation τ) T V W L P O)
    (hu : A.valuation τ<1) (hr : A.valuation r≤1)
    (hs : 1<A.valuation s) (ht : A.valuation t < A.valuation s)
    (hq : A.valuation (t^2/s)≤1) {h : K} (h2 : 2*h=W.coeff 2) :
    reads A (2*(c-h*s)) (red A (t^2/s)*red A (L.coeff 6)+red A (P.coeff 8)) := by
  let e := P.coeff 11
  let y := V.coeff 6*P.coeff 8-P.coeff 6+
    e*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5)
  let b := O.coeff 10+r^2+r*(W.coeff 2*e)
  let v := A.valuation
  have sp := zero_lt_one.trans hs
  have sn := v.ne_zero_iff.mp sp.ne'
  obtain ⟨_,r10,_⟩ := rows
  have eq : 2*(c-h*s)=t^2/s*L.coeff 6+(P.coeff 8-T.coeff 9*e)-s⁻¹*b-t/s*y := by
    unfold b y e
    rw [mul_sub,←mul_assoc (2:K) h,h2]
    field_simp
    linear_combination -r10
  have he : v e<1 := ((a.p 11).2 (by decide)).trans_lt hu
  have yi : v y≤1 := v.map_add_le
    (v.map_sub_le (Six.times_bounded v (a.v0 6).1 (a.p 8).1) (a.p 6).1)
    (Six.times_bounded v he.le (v.map_sub_le
      (v.map_sub_le (a.t 7).1 (Six.times_bounded v (a.w 1).1 (a.v0 6).1))
      (Six.times_bounded v (a.t 10).1 (a.v0 5).1)))
  have bi : v b≤1 := v.map_add_le (v.map_add_le (a.o 10).1
    (by rw [map_pow];exact pow_le_one₀ zero_le hr))
    (Six.times_bounded v hr (Six.times_bounded v (a.w 2).1 he.le))
  have si : A.valuation s⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hs
  have hs' : A.valuation (t/s)<1 := by rw [map_div₀];exact (div_lt_one₀ sp).mpr ht
  rw [eq]
  have l := (reads.of_le hq).mul (reads.of_le (a.l 6).1)
  have p := (reads.of_le (a.p 8).1).sub ((reads.of_le (a.t 9).1).mul (reads.of_lt he))
  have q := (l.add p).sub ((reads.of_lt si).mul (reads.of_le bi))
  simpa only [mul_zero,sub_zero,zero_mul] using q.sub ((reads.of_lt hs').mul (reads.of_le yi))

#print axioms Top.center
end

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}
variable {T V W L P O : K[X]} {t c s r : K}

theorem Top.r_small (rows : Top T V W L P O t c s r)
    (a : Integral v u T V W L P O) (up : 0<u)
    (two : v 2=1) (hs : 1<v s) (hc : v c≤v s) (ht : v t≤v s)
    (he : v (P.coeff 11)<u) (hp : v (P.coeff 7)<u) : v r<u := by
  let e := P.coeff 11
  have sp := zero_lt_one.trans hs
  have small {y : K} (ly : v y≤1) : v (e*y)<u := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le ly).trans_lt he
  have below {x y : K} (lx : v x≤v s) (ly : v y<u) : v (x*y)<v s*u := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right lx zero_le).trans_lt (mul_lt_mul_of_pos_left ly sp)
  have eq : 2*(s*r)=t*(P.coeff 7-e*V.coeff 4)-O.coeff 11-s*(e*W.coeff 2)+c*e := by
    obtain ⟨k,_⟩ := rows
    unfold e
    linear_combination -k
  have bd : v (2*(s*r))<v s*u := by
    rw [eq]
    exact v.map_add_lt (v.map_sub_lt (v.map_sub_lt
      (below ht (v.map_sub_lt hp (small (a.v0 4).1)))
      (((a.o 11).2 (by decide)).trans_lt (lt_mul_of_one_lt_left up hs)))
      (below le_rfl (small (a.w 2).1))) (below hc he)
  rw [map_mul,two,one_mul,map_mul] at bd
  exact (mul_lt_mul_iff_right₀ sp).mp bd

theorem Top.l_small (rows : Top T V W L P O t c s r)
    (a : Integral v u T V W L P O) (up : 0<u)
    (two : v 2=1) (hs : 1<v s) (hc : v c≤v s) (ht : v t<v s) (sq : v (t^2)≤v s)
    (he : v (P.coeff 11)<u) (hp : v (P.coeff 7)<u)
    (hg : v (L.coeff 5)<u) : v (s*W.coeff 1)<u := by
  have hr := rows.r_small a up two hs hc ht.le he hp
  have sp := zero_lt_one.trans hs
  obtain ⟨hT,hV,hW,hL,hP,hO⟩ := a
  let e := P.coeff 11
  have sm {x y : K} (h : v x≤1) (k : v y<u) : v (x*y)<u := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le h).trans_lt k
  have ms {x y : K} (h : v x<u) (k : v y≤1) : v (x*y)<u := by
    rw [mul_comm]
    exact sm k h
  have lift {x : K} (h : v x≤u) : v x<v s*u := h.trans_lt (lt_mul_of_one_lt_left up hs)
  have sc {x y : K} (h : v x≤v s) (k : v y<u) : v (x*y)<v s*u := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right h zero_le).trans_lt (mul_lt_mul_of_pos_left k sp)
  obtain ⟨_,_,h9⟩ := rows
  apply (mul_lt_mul_iff_right₀ sp).mp
  rw [←map_mul]
  have eq : s*(s*W.coeff 1) =
      O.coeff 9-t^2*L.coeff 5+c*(2*r-V.coeff 6*e)+s*((2*V.coeff 6)*r)-
      s*(P.coeff 7-e*T.coeff 8)-r*P.coeff 8+
      t*(V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5))+r*(e*T.coeff 9) := by
    dsimp only [e]
    linear_combination h9
  have hlo : v (V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)) ≤ u := by
    have vx : v (V.coeff 5*P.coeff 8)≤u := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hP 8).1).trans ((hV 5).2 (by decide))
    have k := v.map_sub_le (v.map_sub_le vx ((hP 5).2 (by decide))) (sm (hW 2).1 hp).le
    have low : v (T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)≤1 :=
      v.map_sub_le (v.map_sub_le (hT 6).1 (Six.times_bounded v (hW 0).1 (hV 6).1))
        (Six.times_bounded v (hT 9).1 (hV 5).1)
    exact v.map_add_le k (ms he low).le
  rw [eq]
  refine v.map_add_lt (v.map_add_lt (v.map_sub_lt (v.map_sub_lt (v.map_add_lt
    (v.map_add_lt (v.map_sub_lt (lift ((hO 9).2 (by decide))) (sc sq hg)) ?_) ?_) ?_) ?_) ?_) ?_
  · exact sc hc (v.map_sub_lt (sm two.le hr) (sm (hV 6).1 he))
  · exact sc le_rfl (sm (Six.times_bounded v two.le (hV 6).1) hr)
  · exact sc le_rfl (v.map_sub_lt hp (ms he (hT 8).1))
  · exact lift (ms hr (hP 8).1).le
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_left hlo zero_le).trans_lt (mul_lt_mul_of_pos_right ht up)
  · exact lift (ms hr (Six.times_bounded v (hP 11).1 (hT 9).1)).le

#print axioms Top.r_small
#print axioms Top.l_small
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
