import SecondPoleLinkShiftPair

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
variable {R : Type} [CommRing R] [Nontrivial R]

theorem shift_cut_identity {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (j : ℕ) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    cut V (X^4*V-T) j=0-L.coeff j-W.coeff 2*cut V (X^2*V) j-W.coeff 1*cut V (X*V) j := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  have hw : Centered W 4 := w_top hy ht
  have hv : Centered V 8 := v_top hy ht
  have hW : W=X^4+C (W.coeff 2)*X^2+C (W.coeff 1)*X+C (W.coeff 0) := by
    ext i
    have h3 : W.coeff 3=0 := hw.prev (by decide)
    by_cases hi : i≤4
    · interval_cases i <;> norm_num [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,h3,hw.top]
    have h0 := coeff_eq_zero_above hw.degree.le (Nat.lt_of_not_ge hi)
    rw [coeff_add,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul,coeff_C_mul,coeff_X_pow,
      coeff_X,coeff_C,h0]
    simp [show i≠0 by omega,show i≠1 by omega,show i≠2 by omega,show i≠4 by omega]
  have he : X^4*V-T=0-L-C (W.coeff 2)*(X^2*V)-C (W.coeff 1)*(X*V)-C (W.coeff 0)*V := by
    have hT : T=L+V*W := (modByMonic_add_div T V).symm
    linear_combination -hT-V*hW
  have hl : cut V L j=L.coeff j := by
    have h8 : L.coeff 8=0 := coeff_eq_zero_of_natDegree_lt (l_bound hy ht)
    rw [cut,h8,zero_mul,sub_zero]
  have hh : cut V V j=0 := by rw [cut,hv.top,one_mul,sub_self]
  have hz : cut V 0 j=0 := by simp [cut]
  change cut V (X^4*V-T) j=0-L.coeff j-W.coeff 2*cut V (X^2*V) j-W.coeff 1*cut V (X*V) j
  rw [he]
  simp only [cut_sub,cut_mul,hh,mul_zero,sub_zero,hz,hl]

theorem shift_cut_pair {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) (j : ℕ) (hj : j=5 ∨ j=6 ∨ j=7) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let U := shiftPair s r
    let D := cut V (X^2*V) j
    let E := cut V (X*V) j
    cut V (Y%ₘdFactor T W t c s r) j= cut V (Y%ₘT) j+
      t*cut V (shiftFirst T V W P) j+t^2*cut V (shiftNext V W P L) j-
      t^3*(2*W.coeff (j-4)-V.coeff j)-c*cut V P j-2*c*t*L.coeff j+
      s*cut V (shiftColumn T P 1) j+r*cut V (shiftColumn T P 0) j+
      s*t*cut V (shiftCross V W P L 1) j+r*t*cut V (shiftCross V W P L 0) j-
      3*t^2*U.coeff (j-4)+
      (2*c*s-W.coeff 2*s^2)*D+(2*c*r-W.coeff 1*s^2)*E-
      s^2*L.coeff j+2*s*r*cut V (X^3*V) j+r^2*D := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let U := shiftPair s r
  have hw : Centered W 4 := w_top hy ht
  have hv : Centered V 8 := v_top hy ht
  have hu : U.natDegree≤2 := shiftPair_bound _ _
  have hwu : (W*U).natDegree≤6 := natDegree_mul_le.trans (by rw [hw.degree];omega)
  have hh : cut V V j=0 := by rw [cut,hv.top,one_mul,sub_self]
  have hL : cut V L j=L.coeff j := by
    have h8 : L.coeff 8=0 := coeff_eq_zero_of_natDegree_lt (l_bound hy ht)
    rw [cut,h8,zero_mul,sub_zero]
  have hWU : cut V (W*U) j=U.coeff (j-4) := by
    rw [cut,coeff_eq_zero_above hwu (by decide : 6<8),zero_mul,sub_zero]
    rcases hj with rfl|rfl|rfl
    · have h := coeff_mul_next_bound hw.degree.le hu (by decide) (by decide)
      rw [hw.top,hw.prev (by decide),one_mul,zero_mul,add_zero] at h
      exact h
    · have h := high_coeff_mul hw.degree.le hu
      rw [hw.top,one_mul] at h
      exact h
    rw [coeff_eq_zero_above hwu (by decide : 6<7),
      coeff_eq_zero_above hu (by decide : 2<7-4)]
  have hWW : cut V (W*W) j=2*W.coeff (j-4)-V.coeff j := by
    by_cases h7 : j=7
    · subst j
      have h₇ : (W*W).coeff 7=0 := (hw.mul hw).prev (by decide)
      have h₃ : W.coeff (7-4)=0 := hw.prev (by decide)
      rw [cut,h₇,(hw.mul hw).top,h₃,mul_zero,one_mul]
    have hs := cut_shifted_square (V:=V) hw s r j (by omega)
    change cut V (W*W+C 3*(W*U)) j=2*W.coeff (j-4)+3*U.coeff (j-4)-V.coeff j at hs
    rw [cut_add,cut_mul,hWU] at hs
    linear_combination hs
  have hU : U*V=C s*(X^2*V)+C r*(X*V) := by unfold U shiftPair;ring
  let J := shiftTail V W (pOf Y T) t c s r
  obtain ⟨hJ,h⟩ := shift_full_remainder hy ht hl h10 h9 t c s r
  change J.natDegree≤4 at hJ
  have hj' : cut V J j=0 := by
    rw [cut,coeff_eq_zero_above hJ (by omega : 4<j),coeff_eq_zero_above hJ (by decide : 4<8),
      zero_mul,sub_zero]
  have hc := shift_cut_identity hy ht j
  dsimp only at hc ⊢
  rw [h]
  unfold U V at hU
  unfold V W at hWW
  unfold V W U at hWU
  unfold V L at hL
  unfold J at hj'
  unfold W at hj'
  unfold V at hh hj'
  simp only [cut_add,cut_sub,cut_mul,hU,hWW,hWU,hL,hh,hj',hc]
  ring

#print axioms shift_cut_identity
#print axioms shift_cut_pair
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
variable {R : Type} [CommRing R]

structure ShiftForm (R : Type) where
  O : R
  L : R
  D : R
  N : R
  Cc : R
  U : R
  V : R
  Xs : R
  Xr : R
  Z : R

def ShiftForm.row (p : ShiftForm R) (t c s r f a : R) :=
  p.O+t*p.L+t^2*p.D+t^3*p.N+c*p.Cc-2*c*t*f+
  s*(p.U+t*p.Xs)+r*(p.V+t*p.Xr)+s*r*p.Z-s^2*f-3*t^2*a

def ShiftForm.good (p : ShiftForm R) (g : Grade R) (j : ℕ) : Prop :=
  g.pure j p.O ∧ g.pure j p.L ∧ g.pure j p.D ∧ g.pure j p.N ∧ g.pure j p.Cc ∧
  g.pure (j-2) p.U ∧ g.pure (j-1) p.V ∧ g.pure (j-2) p.Xs ∧
  g.pure (j-1) p.Xr ∧ g.pure (j-3) p.Z

def shiftForm (T V W P L O : R[X]) (j : ℕ) : ShiftForm R :=
  let d := cut V (X^2*V) j
  let b := cut V (X*V) j
  let e := P.coeff 11
  ⟨cut V O j-d*O.coeff 10-b*O.coeff 9,
   cut V (shiftFirst T V W P) j-d*sevenA T V W P-b*sevenB T V W P,
   cut V (shiftNext V W P L) j+d*L.coeff 6+b*L.coeff 5,
   V.coeff j-2*(if j=3 then W.coeff 2*W.coeff 1 else W.coeff (j-4)),
   b*(V.coeff 6*e)-cut V P j,
   cut V (shiftColumn T P 1) j+d*(P.coeff 8-T.coeff 9*e)+b*(P.coeff 7-e*T.coeff 8),
   cut V (shiftColumn T P 0) j-d*(W.coeff 2*e)+b*(P.coeff 8-e*T.coeff 9),
   cut V (shiftCross V W P L 1) j,cut V (shiftCross V W P L 0) j,
   2*(cut V (X^3*V) j-b*V.coeff 6)⟩

variable [Nontrivial R]

/-- Use the two upper rows to remove both cs and cr simultaneously.
All coefficients in this polynomial are independent of t,c,s,r. -/
theorem shift_form_identity {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c s r : R) (hr : r^2=0) (j : ℕ) (hj : j=5 ∨ j=6 ∨ j=7) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let Z := Y%ₘdFactor T W t c s r
    (shiftForm T V W P L (Y%ₘT) j).row t c s r (L.coeff j) (if j=6 then s else if j=5 then r else 0)=
      cut V Z j-cut V (X^2*V) j*Z.coeff 10-cut V (X*V) j*Z.coeff 9 := by
  obtain ⟨_,h6,h5,_⟩ := three_low_slots hy ht hl h10 h9 t c s r
  have h := shift_cut_pair hy ht hl h10 h9 t c s r j hj
  have hz : (shiftPair s r).coeff (j-4)=(if j=6 then s else if j=5 then r else 0) := by
    rcases hj with rfl|rfl|rfl <;> norm_num [shiftPair,coeff_C_mul,coeff_X_pow,coeff_X]
  dsimp only at h ⊢
  rw [h,h6,h5,hz,hr]
  unfold ShiftForm.row shiftForm sevenA sevenB
  simp only [ite_eq_right (by omega : j≠3)]
  ring

#print axioms ShiftForm
#print axioms ShiftForm.row
#print axioms ShiftForm.good
#print axioms shiftForm
#print axioms shift_form_identity
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

variable {R : Type} [CommRing R]

theorem shift_cut_mono (g : Grade R) {V P : R[X]} (hv : g.Good V) (hp : g.Good P)
    (j i : ℕ) (hi : i≤j) (h : i≤8) :
    g.pure (j-i) (cut V (X^i*P) j) := by
  rw [cut,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left hi,ite_eq_left h,sub_eq_add_neg]
  exact g.add (hp (j-i)) (g.neg (g.period (by omega) (g.mul (hp (8-i)) (hv j))))

theorem shift_column_grade (g : Grade R) {T V W P L : R[X]}
    (ht : g.Good T) (hv : g.Good V) (hw : g.Good W) (hp : g.Good P) (hl : g.Good L)
    (j : ℕ) (hj : j=3 ∨ j=5 ∨ j=6 ∨ j=7) (i : ℕ) (hi : i≤1) :
    g.pure (j-(i+1)) (cut V (shiftColumn T P i) j) ∧
    g.pure (j-(i+1)) (cut V (shiftCross V W P L i) j) := by
  have ho : g.Good (shiftOrigin V P) := by
    have hc : g.pure 0 (P.coeff 8-V.coeff 5*P.coeff 11) := by
      rw [sub_eq_add_neg]
      exact g.add (g.period (by decide) (hp 8))
        (g.neg (g.period (by decide) (g.mul (hv 5) (hp 11))))
    exact g.good_sub (g.mono (g.neg (g.period (by decide) (hp 11)))) (g.constant hc)
  have hh : cut V 0 j=0 := by simp [cut]
  have h2 : g.pure 0 (2:R) := by rw [←one_add_one_eq_two];exact g.add g.one g.one
  have hA := shift_cut_mono g hv hp j (i+1) (by omega) (by omega)
  have hB := shift_cut_mono g hv ht j i (by omega) (by omega)
  have hC := shift_cut_mono g hv hl j (i+1) (by omega) (by omega)
  have hD := shift_cut_mono g hv hw j i (by omega) (by omega)
  have hE := shift_cut_mono g hv ho j (i+1) (by omega) (by omega)
  unfold shiftColumn shiftCross
  simp only [cut_add,cut_sub,cut_mul,hh]
  simp only [zero_sub]
  simp only [sub_eq_add_neg]
  have hC' : g.pure (j-(i+1)) (2*cut V (X^(i+1)*L) j) := by
    have hc := g.mul h2 hC
    rwa [zero_add] at hc
  refine ⟨g.add (g.neg hA) (g.period (by omega) (g.mul (hp 11) hB)),?_⟩
  exact g.add (g.add (g.neg hC') (g.period (by omega) (g.mul (hp 11) hD))) (g.neg hE)

theorem shift_form_good (g : Grade R) {T V W P L O : R[X]}
    (ht : g.Good T) (hv : g.Good V) (hw : g.Good W) (hp : g.Good P)
    (hl : g.Good L) (ho : g.Good O) (j : ℕ) (hj : j=3 ∨ j=5 ∨ j=6 ∨ j=7) :
    (shiftForm T V W P L O j).good g j := by
  have plus {i j : ℕ} {a b : R} (ha : g.pure i a) (hb : g.pure j b)
      (h : j%4=i%4) : g.pure i (a+b) := g.add ha (g.period h hb)
  have minus {i j : ℕ} {a b : R} (ha : g.pure i a) (hb : g.pure j b)
      (h : j%4=i%4) : g.pure i (a-b) := by
    rw [sub_eq_add_neg]
    exact g.add ha (g.neg (g.period h hb))
  have hA : g.pure 2 (sevenA T V W P) :=
    g.period (by decide) (plus (minus (g.mul (hv 6) (hp 8)) (hp 6) (by decide))
      (g.mul (hp 11) (minus (minus (ht 7) (g.mul (hw 1) (hv 6)) (by decide))
        (g.mul (ht 10) (hv 5)) (by decide))) (by decide))
  have hB : g.pure 1 (sevenB T V W P) :=
    g.period (by decide) (plus (minus (minus (g.mul (hv 5) (hp 8)) (hp 5) (by decide))
        (g.mul (hw 2) (hp 7)) (by decide))
      (g.mul (hp 11) (minus (minus (ht 6) (g.mul (hw 0) (hv 6)) (by decide))
        (g.mul (ht 9) (hv 5)) (by decide))) (by decide))
  have h2 : g.pure 0 (2:R) := by rw [←one_add_one_eq_two];exact g.add g.one g.one
  have hJ : g.Good (shiftOrigin V P) := by
    have h : g.pure 0 (P.coeff 8-V.coeff 5*P.coeff 11) :=
      g.period (by decide) (minus (hp 8) (g.mul (hv 5) (hp 11)) (by decide))
    exact g.good_sub (g.mono (g.neg (g.period (by decide) (hp 11)))) (g.constant h)
  have hF : g.Good (shiftFirst T V W P) :=
    g.good_sub (g.good_sub g.good_zero (g.good_mul hw hp)) (g.good_mul ht hJ)
  have hN : g.Good (shiftNext V W P L) :=
    g.good_sub (g.good_sub g.good_zero (g.good_mul hw hl)) (g.good_mul hw hJ)
  have hd := shift_cut_mono g hv hv j 2 (by omega) (by decide)
  have he := shift_cut_mono g hv hv j 1 (by omega) (by decide)
  rw [pow_one] at he
  have hm := shift_cut_mono g hv hv j 3 (by omega) (by decide)
  have h₁ := shift_column_grade g ht hv hw hp hl j hj 1 le_rfl
  have h₀ := shift_column_grade g ht hv hw hp hl j hj 0 (by decide)
  have hc := g.mul he (g.mul (hv 6) (hp 11))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,h₁.2,h₀.2,?_⟩
  · exact minus (minus (cut_good g hv ho j) (g.mul hd (ho 10)) (by omega))
      (g.mul he (ho 9)) (by omega)
  · exact minus (minus (cut_good g hv hF j) (g.mul hd hA) (by omega))
      (g.mul he hB) (by omega)
  · exact plus (plus (cut_good g hv hN j) (g.mul hd (hl 6)) (by omega))
      (g.mul he (hl 5)) (by omega)
  · by_cases h3 : j=3
    · subst j
      exact minus (hv 3) (g.mul h2 (g.mul (hw 2) (hw 1))) (by decide)
    change g.pure j (V.coeff j-2*(if j=3 then W.coeff 2*W.coeff 1 else W.coeff (j-4)))
    rw [ite_eq_right h3]
    exact minus (hv j) (g.mul h2 (hw (j-4))) (by omega)
  · exact minus (g.period (by omega) hc) (cut_good g hv hp j) rfl
  · exact plus (plus h₁.1 (g.mul hd (minus (hp 8) (g.mul (ht 9) (hp 11)) (by decide))) (by omega))
      (g.mul he (minus (hp 7) (g.mul (hp 11) (ht 8)) (by decide))) (by omega)
  · exact plus (minus h₀.1 (g.mul hd (g.mul (hw 2) (hp 11))) (by omega))
      (g.mul he (minus (hp 8) (g.mul (hp 11) (ht 9)) (by decide))) (by omega)
  exact g.period (by omega) (g.mul h2 (minus hm (g.mul he (hv 6)) (by omega)))

#print axioms shift_cut_mono
#print axioms shift_column_grade
#print axioms shift_form_good
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


