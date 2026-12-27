import FirstPoleWideOriginal

/-! The three upper remainder rows and their combination with the seventh projection, including all linear errors and the positive square. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 5100000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}

variable {T V W L P O : K[X]} {t c s r : K}


def e11 (V W P O : K[X]) (z x : K) :=
  z*O.coeff 11-(P.coeff 7-P.coeff 11*V.coeff 4)+x*P.coeff 11*W.coeff 2

def e10 (T V W P O : K[X]) (z x y : K) :=
  z*O.coeff 10-x*(P.coeff 8-T.coeff 9*P.coeff 11)+y*W.coeff 2*P.coeff 11+
    (V.coeff 6*P.coeff 8-P.coeff 6+
      P.coeff 11*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5))

def e9 (T V W P O : K[X]) (z x y : K) :=
  let p := P.coeff 11
  z*O.coeff 9-x*(P.coeff 7-p*T.coeff 8)-y*P.coeff 8+
    (V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
      p*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5))+y*p*T.coeff 9

theorem Top.normalized (rows : Top T V W L P O t c s r) {z : K} (e : z*t=1) :
    let x := z*s
    let y := z*r
    let q := z^2*c
    let p := P.coeff 11
    0=z*e11 V W P O z x-q*p+2*x*y ∧
    0=z*e10 T V W P O z x y-L.coeff 6+2*q*s+y^2-W.coeff 2*x^2 ∧
    0=z*e9 T V W P O z x y-L.coeff 5+2*q*r-q*V.coeff 6*p-
      W.coeff 1*x^2+2*V.coeff 6*x*y := by
  intro x y q p
  obtain ⟨a,b,d⟩ := rows.scaled z
  rw [e] at a b d
  simp only [coeff_C_mul] at a b d
  dsimp only [x,y,q,p,e9,e10,e11]
  refine ⟨?_,?_,?_⟩
  · linear_combination a
  · linear_combination b
  linear_combination d

theorem Integral.upper_errors (a : Integral v u T V W L P O)
    {z x y : K} (hu : u≤1) (hz : v z≤1) (hx : v x≤1) (hy : v y≤u) :
    v (e11 V W P O z x)≤u ∧ v (e10 T V W P O z x y)≤1 ∧ v (e9 T V W P O z x y)≤u := by
  obtain ⟨hT,hV,hW,_,hP,hO⟩ := a
  let e := P.coeff 11
  have he : v e≤u := (hP 11).2 (by decide)
  have sm {a b : K} (ha : v a≤1) (hb : v b≤u) : v (a*b)≤u := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le ha).trans hb
  have ms {a b : K} (ha : v a≤u) (hb : v b≤1) : v (a*b)≤u := by
    rw [mul_comm]
    exact sm hb ha
  have y0 : v (V.coeff 6*P.coeff 8-P.coeff 6+
      e*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5))≤1 :=
    v.map_add_le (v.map_sub_le (Six.times_bounded v (hV 6).1 (hP 8).1) (hP 6).1)
      (Six.times_bounded v (he.trans hu) (v.map_sub_le
        (v.map_sub_le (hT 7).1 (Six.times_bounded v (hW 1).1 (hV 6).1))
        (Six.times_bounded v (hT 10).1 (hV 5).1)))
  have hlo : v (V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)) ≤ u := by
    exact v.map_add_le (v.map_sub_le (v.map_sub_le
      (ms ((hV 5).2 (by decide)) (hP 8).1) ((hP 5).2 (by decide)))
      (sm (hW 2).1 ((hP 7).2 (by decide))))
      (ms he (v.map_sub_le (v.map_sub_le (hT 6).1
        (Six.times_bounded v (hW 0).1 (hV 6).1)) (Six.times_bounded v (hT 9).1 (hV 5).1)))
  refine ⟨?_,?_,?_⟩
  · exact v.map_add_le (v.map_sub_le (sm hz ((hO 11).2 (by decide)))
      (v.map_sub_le ((hP 7).2 (by decide)) (ms he (hV 4).1))) (ms (sm hx he) (hW 2).1)
  · exact v.map_add_le (v.map_add_le
      (v.map_sub_le (Six.times_bounded v hz (hO 10).1)
        (Six.times_bounded v hx (v.map_sub_le (hP 8).1
          (Six.times_bounded v (hT 9).1 (he.trans hu)))))
      (Six.times_bounded v (Six.times_bounded v (hy.trans hu) (hW 2).1) (he.trans hu))) y0
  exact v.map_add_le (v.map_add_le (v.map_sub_le (v.map_sub_le
    (sm hz ((hO 9).2 (by decide))) (sm hx (v.map_sub_le
      ((hP 7).2 (by decide)) (ms he (hT 8).1)))) (ms hy (hP 8).1)) hlo)
    (ms (ms hy (he.trans hu)) (hT 9).1)

#print axioms Top.normalized
#print axioms Integral.upper_errors
end

section

open Peak.Wide

def e7 (T V W P O : K[X]) (z x y : K) :=
  z*O.coeff 7-(Peak.Wide.lin T V W P 1 x y).coeff 7

theorem seven_column (V L P : K[X]) (z x y : K)
    (hv : Centered V 8) (hl : L.natDegree≤6) :
    cut V 7 (Peak.Wide.slope V L P z 1 x y) =
      2*x*V.coeff 5+2*y*V.coeff 6-z*P.coeff 7 := by
  have f : Peak.Wide.slope V L P z 1 x y=C (2*x)*(X^2*V)+C (2*y)*(X*V)-
      C z*P-C 2*L+C (P.coeff 11)*X^3 := by
    simp only [Peak.Wide.slope,Peak.Wide.B,map_mul,map_ofNat,map_one]
    ring
  have v7 : V.coeff 7=0 := hv.prev (by decide)
  have l7 : L.coeff 7=0 := coeff_eq_zero_above hl (by decide)
  rw [f,cut,v7,mul_zero,sub_zero]
  simp only [coeff_add,coeff_sub,coeff_C_mul]
  norm_num [coeff_X_mul,coeff_X_pow_mul',coeff_X_pow,l7]

theorem seven_quad (T V W L P : K[X]) (x y : K) (eq : T=L+V*W)
    (hv : Centered V 8) (hw : Centered W 4) (hl : L.natDegree≤6) :
    (Peak.Wide.quad T V W L P 1 x y).coeff 7 =
      -x^2*(W.coeff 2*V.coeff 5+W.coeff 1*V.coeff 6)+2*x*y*V.coeff 4+y^2*V.coeff 5-
      (L.coeff 3+W.coeff 2*L.coeff 5+W.coeff 1*L.coeff 6)-2*x*L.coeff 5-
      2*y*L.coeff 6+P.coeff 11 := by
  let B := Peak.Wide.B x y
  let J := Peak.Wide.J V P 1 x y
  have v7 : V.coeff 7=0 := hv.prev (by decide)
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  have l7 : L.coeff 7=0 := coeff_eq_zero_above hl (by decide)
  have raw : (W*L).coeff 7=L.coeff 3+W.coeff 2*L.coeff 5+W.coeff 1*L.coeff 6 := by
    rw [SecondPole.coeff_window hw.degree.le hl 7 (by decide)]
    norm_num [SecondPole.divWindow,hw.top,w3]
    ring
  have t7 : T.coeff 7=V.coeff 3+W.coeff 2*V.coeff 5+W.coeff 1*V.coeff 6 := by
    rw [eq,coeff_add,l7,zero_add,mul_comm V W,
      SecondPole.coeff_window hw.degree.le hv.degree.le 7 (by decide)]
    norm_num [SecondPole.divWindow,hw.top,w3,v7]
    ring
  have bl : (B*L).coeff 7=x*L.coeff 5+y*L.coeff 6 := by
    unfold B Peak.Wide.B
    rw [add_mul,mul_assoc,mul_assoc (C y),coeff_add,coeff_C_mul,coeff_C_mul,
      coeff_X_pow_mul',ite_eq_left (by decide)]
    change x*L.coeff 5+y*(X*L).coeff (6+1)=_
    rw [coeff_X_mul]
  have bv : (B*B*V).coeff 7=x^2*V.coeff 3+2*x*y*V.coeff 4+y^2*V.coeff 5 := by
    have e : B*B*V=C (x^2)*(X^4*V)+C (2*x*y)*(X^3*V)+C (y^2)*(X^2*V) := by
      unfold B Peak.Wide.B
      simp only [map_mul,map_pow,map_ofNat]
      ring
    rw [e,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      coeff_X_pow_mul',ite_eq_left (by decide),coeff_X_pow_mul',ite_eq_left (by decide),
      coeff_X_pow_mul',ite_eq_left (by decide)]
  have wj : ((W+B)*J).coeff 7= -P.coeff 11 := by
    have lo : B.natDegree≤2 := by unfold B Peak.Wide.B;compute_degree!
    have q : (W+B).natDegree≤4 := bound_add_same hw.degree.le (lo.trans (by decide))
    have w4 : (W+B).coeff 4=1 := by
      rw [coeff_add,hw.top,coeff_eq_zero_above lo (by decide),add_zero]
    have e : (W+B)*J=C (-(P.coeff 11))*(X^3*(W+B))+
        C (-(x*P.coeff 11))*(X^1*(W+B))+
        C (-(P.coeff 8-V.coeff 5*P.coeff 11)-y*P.coeff 11)*(W+B) := by
      unfold J Peak.Wide.J
      simp only [one_mul,neg_one_mul]
      ring
    rw [e,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      coeff_X_pow_mul',ite_eq_left (by decide),coeff_X_pow_mul',ite_eq_left (by decide),
      show (W+B).coeff (7-3)=1 from w4,
      show (W+B).coeff (7-1)=0 from coeff_eq_zero_above q (by decide),
      coeff_eq_zero_above q (by decide : 4<7)]
    ring
  have e : Peak.Wide.quad T V W L P 1 x y=
      B*B*V-C (x^2)*T-(W*L+C 2*(B*L))-(W+B)*J := by
    unfold Peak.Wide.quad Peak.Wide.Q Peak.Wide.E B J
    rw [one_pow,map_one,one_mul,mul_one,add_mul,mul_assoc (C 2)]
  rw [e,coeff_sub,coeff_sub,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,bv,t7,raw,bl,wj]
  ring

#print axioms seven_column
#print axioms seven_quad
end

section
variable {T V W L P O : K[X]} {t c s r : K}


def rem7 (T V W P O : K[X]) (z x y : K) :=
  e7 T V W P O z x y - V.coeff 5*e10 T V W P O z x y -
    V.coeff 6*e9 T V W P O z x y -
    (V.coeff 4-V.coeff 6^2)*e11 V W P O z x

theorem Top.row_seven (rows : Top T V W L P O t c s r)
    (ht : T=L+V*W) (hv : Centered V 8) (hw : Centered W 4) (hl : L.natDegree≤6)
    {z : K} (e : z*t=1) (eq : cut V 7 (Peak.main T V W L P O t c s r)=0) :
    let x := z*s
    let y := z*r
    let q := z^2*c
    let p := P.coeff 11
    let n := V.coeff 4*p-P.coeff 7
    0=(V.coeff 6-W.coeff 2)*L.coeff 5+(V.coeff 5-W.coeff 1)*L.coeff 6-
        L.coeff 3+p+q*n-2*x*L.coeff 5-2*y*L.coeff 6+z*rem7 T V W P O z x y := by
  intro x y q p n
  have sn : z≠0 := by intro h;rw [h,zero_mul] at e;exact zero_ne_one e
  have v7 : V.coeff 7=0 := hv.prev (by decide)
  have m := Peak.Wide.scale_cut (T:=T) L P O z t c s r 7 (by decide) hv hw
  rw [eq,mul_zero,e,(Peak.Wide.cube_slots hv hw 1 (z*s) (z*r)).1,sub_zero,
    seven_column _ _ _ _ _ _ hv hl] at m
  have b : 0=(Peak.Wide.lower T V W L P O z 1 x y).coeff 7+
      q*(2*s*V.coeff 5+2*r*V.coeff 6-P.coeff 7) := by
    rw [cut,v7,mul_zero,sub_zero] at m
    apply mul_left_cancel₀ sn
    unfold x y q
    linear_combination m
  rw [Peak.Wide.lower,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,
    seven_quad T V W L P x y ht hv hw hl] at b
  obtain ⟨r11,r10,r9⟩ := rows.normalized e
  change 0=z*e11 V W P O z x-q*p+2*x*y at r11
  change 0=z*e10 T V W P O z x y-L.coeff 6+2*q*s+y^2-W.coeff 2*x^2 at r10
  change 0=z*e9 T V W P O z x y-L.coeff 5+2*q*r-q*V.coeff 6*p-W.coeff 1*x^2+
    2*V.coeff 6*x*y at r9
  unfold rem7 e7 n p
  unfold p at r11 r9
  linear_combination b-V.coeff 5*r10-V.coeff 6*r9-(V.coeff 4-V.coeff 6^2)*r11

#print axioms Top.row_seven
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
