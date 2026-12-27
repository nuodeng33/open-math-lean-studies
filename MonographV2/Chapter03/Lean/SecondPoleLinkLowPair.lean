import SecondPoleLinkShifted
import SecondGradeDivision
import SecondPoleLinkScaling
import Mathlib.Algebra.DualNumber
import SecondPoleLinkSevenLimit

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 13000

variable {R : Type} [CommRing R]

theorem cut_good (g : Grade R) {V p : R[X]} (hv : g.Good V) (hp : g.Good p)
    (j : ℕ) : g.pure j (cut V p j) := by
  have h : g.pure j (p.coeff 8*V.coeff j) :=
    g.period (by omega) (g.mul (hp 8) (hv j))
  rw [cut,sub_eq_add_neg]
  exact g.add (hp j) (g.neg h)

theorem pair_aux_grade (g : Grade R) {T V W P L : R[X]} {s r : R}
    (ht : g.Good T) (hv : g.Good V) (hw : g.Good W) (hp : g.Good P) (hl : g.Good L)
    (hs : g.pure 2 s) (hr : g.pure 1 r) :
    g.Good (lowOne T V W P s r) ∧ g.Good (lowTwo T V W P L s r) ∧
      g.Good (shiftPair s r*V) := by
  let U := shiftPair s r
  have hu : g.Good U :=
    g.good_add (g.mono hs) (by simpa only [pow_one] using g.mono hr)
  have he : g.pure 1 (-(s*P.coeff 11)) :=
    g.neg (g.period (by decide) (g.mul hs (hp 11)))
  have hc : g.pure 0 (P.coeff 8-V.coeff 5*P.coeff 11+r*P.coeff 11) := by
    rw [sub_eq_add_neg]
    exact g.add (g.add (g.period (by decide) (hp 8)) (g.neg
      (g.period (by decide) (g.mul (hv 5) (hp 11))))) (g.period (by decide) (g.mul hr (hp 11)))
  have h3 : g.pure 3 (-(P.coeff 11)) := g.neg (g.period (by decide) (hp 11))
  have hj : g.Good (auxQuot V P s r) :=
    g.good_sub (g.good_add (g.mono h3) (by simpa only [pow_one] using g.mono he)) (g.constant hc)
  have h2 : g.pure 0 (2:R) := by
    rw [←one_add_one_eq_two]
    exact g.add g.one g.one
  have hss : g.pure 0 (s^2) := by
    rw [pow_two]
    exact g.period (by decide) (g.mul hs hs)
  have sum := g.good_add hw hu
  refine ⟨g.good_sub (g.good_sub g.good_zero (g.good_mul sum hp)) (g.good_mul ht hj),?_,
    g.good_mul hu hv⟩
  exact g.good_sub (g.good_sub (g.good_add
    (g.good_sub (g.good_sub g.good_zero (g.good_mul hw hl))
      (g.good_mul (g.constant h2) (g.good_mul hu hl)))
    (g.good_mul (g.good_mul hu hu) hv)) (g.good_mul sum hj)) (g.good_mul (g.constant hss) ht)

theorem shiftPair_mul (s r p : R) :
    shiftPair (p*s) (p*r)=C p*shiftPair s r := by
  unfold shiftPair
  rw [map_mul,map_mul]
  ring

theorem cut_scaled_pair (V : R[X]) (s r p : R) (j : ℕ) :
    cut V (shiftPair (p*s) (p*r)*V) j=p*cut V (shiftPair s r*V) j := by
  rw [shiftPair_mul,mul_assoc,cut_mul]


variable [Nontrivial R]

/-- The error polynomials for both pure rows are read at the original
constants and the two actual scaled displacements. No condition on the
other direction is lost in taking the degree-five coordinate. -/
theorem pair_cut_aux (g : Grade R) {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (hT : g.Good T) (hO : g.Good (Y%ₘT)) (hV : g.Good (vOf Y T))
    (hW : g.Good (wOf Y T)) (hP : g.Good (pOf Y T)) (hL : g.Good (lOf Y T))
    (t c p x y m : R) (hcp : c*p=t*m) (hm : g.pure 0 m)
    (hp : g.pure 0 p) (hx : g.pure 2 x) (hy' : g.pure 1 y)
    (j : ℕ) (hj : j=5 ∨ j=6)
    (heq : cut (vOf Y T) (Y%ₘdFactor T (wOf Y T) t c (t*(p*x)) (t*(p*y))) j=0) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    ∃ a b d e h, g.pure j a ∧ g.pure j b ∧ g.pure j d ∧ g.pure j e ∧ g.pure j h ∧
      0=a+t*b+t^2*d-t^3*(2*W.coeff (j-4)+3*(shiftPair (p*x) (p*y)).coeff (j-4)-
        V.coeff j)-c*e-2*c*t*L.coeff j+2*t^2*h := by
  have hx' : g.pure 2 (p*x) := g.mul hp hx
  have hy'' : g.pure 1 (p*y) := g.mul hp hy'
  obtain ⟨h₁,h₂,_⟩ := pair_aux_grade g hT hV hW hP hL hx' hy''
  have h₃ := (pair_aux_grade g hT hV hW hP hL hx hy').2.2
  refine ⟨_,_,_,_,_,cut_good g hV hO j,cut_good g hV h₁ j,
    cut_good g hV h₂ j,cut_good g hV hP j,
    g.period (by omega) (g.mul hm (cut_good g hV h₃ j)),?_⟩
  have h := low_pair_cut hy ht hl h10 h9 t c (p*x) (p*y) j hj
  dsimp only at h ⊢
  rw [heq,cut_scaled_pair] at h
  rw [show ∀ v : R, 2*c*t*(p*v)=2*t^2*(m*v) from fun v => by
      linear_combination 2*t*v*hcp] at h
  exact h

#print axioms pair_cut_aux
#print axioms cut_good
#print axioms pair_aux_grade
#print axioms cut_scaled_pair
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000


variable {K : Type} [Field K]

def pureRead (j : ℕ) : DualNumber K →+ K where
  toFun z := if j=6 then z.fst else z.snd
  map_zero' := by split <;> rfl
  map_add' := by intro x y;split <;> rfl

theorem pureRead_mul (j : ℕ) (x y : DualNumber K) (hx : x.snd=0) :
    pureRead j (x*y)=x.fst*pureRead j y := by
  by_cases h : j=6
  · subst j;rfl
  change (if j=6 then (x*y).fst else (x*y).snd) =
    x.fst*(if j=6 then y.fst else y.snd)
  rw [ite_eq_right h,ite_eq_right h]
  change x.fst*y.snd+x.snd*y.fst=x.fst*y.snd
  rw [hx,zero_mul,add_zero]

theorem pureRead_scale (j : ℕ) (t c : DualNumber K) (ht : t.snd=0) (hc : c.snd=0)
    (x y v f a b d e h : DualNumber K)
    (hr : 0=a+t*b+t^2*d-t^3*(2*x+3*y-v)-c*e-2*c*t*f+2*t^2*h) :
    0=pureRead j a+t.fst*pureRead j b+t.fst^2*pureRead j d-
      t.fst^3*(2*pureRead j x+3*pureRead j y-pureRead j v)-
      c.fst*pureRead j e-2*c.fst*t.fst*pureRead j f+2*t.fst^2*pureRead j h := by
  have hp := congrArg (pureRead j) hr
  have h₂ : (t^2).snd=0 := by
    rw [pow_two]
    change t.fst*t.snd+t.snd*t.fst=0
    rw [ht,mul_zero,zero_mul,zero_add]
  have h₃ : (t^3).snd=0 := by
    rw [pow_succ]
    change (t^2).fst*t.snd+(t^2).snd*t.fst=0
    rw [ht,h₂,mul_zero,zero_mul,zero_add]
  have ht₂ : (2*t^2).snd=0 := by
    change 2*(t^2).snd+0*(t^2).fst=0
    rw [h₂,mul_zero,zero_mul,zero_add]
  have hct : (2*c*t).snd=0 := by
    change 2*c.fst*t.snd+(2*c.snd+0*c.fst)*t.fst=0
    rw [ht,hc]
    ring
  rw [map_zero,map_add,map_sub,map_sub,map_sub,map_add,map_add,pureRead_mul j t b ht,
    pureRead_mul j (t^2) d h₂,pureRead_mul j (t^3) _ h₃,pureRead_mul j c e hc,
    pureRead_mul j (2*c*t) f hct,pureRead_mul j (2*t^2) h ht₂,map_sub,map_add,
    pureRead_mul j 2 x rfl,pureRead_mul j 3 y rfl] at hp
  simp only [TrivSqZeroExt.fst_pow,TrivSqZeroExt.fst_mul] at hp
  exact hp

#print axioms pureRead
#print axioms pureRead_mul
#print axioms pureRead_scale
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! Keep the target labels in the mixed seventh coefficient. Combining
the seventh, fifth and sixth equations cancels the two pure remainders.
The only quadratic correction in the scaled displacements has a factor π². -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

variable {R : Type} [CommRing R]

def top30 (V W : R[X]) := 3*V.coeff 6+2*W.coeff 2
def top29 (V W : R[X]) := 3*V.coeff 5+2*W.coeff 1

def sevenX (V W : R[X]) := top30 V W*V.coeff 6-4*V.coeff 4

def sevenO (V W O : R[X]) :=
  4*O.coeff 7-top30 V W*O.coeff 9-top29 V W*O.coeff 10

def sevenA (T V W P : R[X]) :=
  V.coeff 6*P.coeff 8-P.coeff 6+
    P.coeff 11*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5)

def sevenB (T V W P : R[X]) :=
  V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
    P.coeff 11*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)

def sevenLin (T V W P : R[X]) (s r : R) :=
  let e := P.coeff 11
  4*(lowOne T V W P s r).coeff 7+
    top30 V W*(s*(P.coeff 7-e*T.coeff 8)+r*(P.coeff 8-e*T.coeff 9)-sevenB T V W P)+
    top29 V W*(s*(P.coeff 8-T.coeff 9*e)-r*W.coeff 2*e-sevenA T V W P)

def sevenQuad (T V W : R[X]) (s r : R) :=
  4*s^2*(V.coeff 3-T.coeff 7)+8*s*r*V.coeff 4+4*r^2*V.coeff 5+
    top30 V W*(W.coeff 1*s^2-2*V.coeff 6*s*r)+top29 V W*(W.coeff 2*s^2-r^2)

variable [Nontrivial R]

theorem corrected_seven {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) (h10 : (pOf Y T).coeff 10=0)
    (h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (t c p s r : R) (hcp : c*p=t) :
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let O := Y%ₘT
    let Z := Y%ₘdFactor T W t c (t*(p*s)) (t*(p*r))
    let A := 2*W.coeff 2-V.coeff 6
    let B := 2*W.coeff 1-V.coeff 5
    let f := L.coeff 6
    let g := L.coeff 5
    let e := P.coeff 11
    let J := 2*L.coeff 3+e-2*W.coeff 1*f-2*W.coeff 2*g
    let h := P.coeff 7-e*V.coeff 4
    sevenO V W Z =
      t^2*(6*e-2*J-3*(A*g+B*f)-2*(A*r+B*s)-8*p*(f*r+g*s))-
      4*c*h+c*e*sevenX V W+sevenO V W O+t*sevenLin T V W P (p*s) (p*r)+
      t^2*p^2*sevenQuad T V W s r := by
  let V := vOf Y T
  let W := wOf Y T
  have h7 := low_mixed_seven hy ht hl h10 h9 t c (p*s) (p*r)
  obtain ⟨_,h5,h6,_⟩ := three_low_slots hy ht hl h10 h9 t c (t*(p*s)) (t*(p*r))
  dsimp only [sevenO,sevenX,sevenLin,sevenA,sevenB,sevenQuad,top30,top29]
  rw [h7,h5,h6]
  let A := 2*W.coeff 2-V.coeff 6
  let B := 2*W.coeff 1-V.coeff 5
  linear_combination -2*t*(A*r+B*s)*hcp

#print axioms sevenX
#print axioms sevenO
#print axioms sevenLin
#print axioms sevenQuad
#print axioms corrected_seven
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {R : Type} [CommRing R]

theorem seven_aux_grade (g : Grade R) {T V W P L O : R[X]} {s r p : R}
    (ht : g.Good T) (hv : g.Good V) (hw : g.Good W) (hp : g.Good P) (hl : g.Good L)
    (ho : g.Good O) (hs : g.pure 2 s) (hr : g.pure 1 r) (hπ : g.pure 0 p) :
    g.pure 0 (sevenX V W) ∧ g.pure 3 (sevenO V W O) ∧
    g.pure 3 (sevenLin T V W P (p*s) (p*r)) ∧ g.pure 3 (sevenQuad T V W s r) := by
  have num (n : ℕ) : g.pure 0 (n:R) := by
    induction n with
    | zero => rw [Nat.cast_zero];exact g.zero 0
    | succ n ih => rw [Nat.cast_succ];exact g.add ih g.one
  have plus {i j : ℕ} {a b : R} (ha : g.pure i a) (hb : g.pure j b)
      (h : j%4=i%4) : g.pure i (a+b) := g.add ha (g.period h hb)
  have minus {i j : ℕ} {a b : R} (ha : g.pure i a) (hb : g.pure j b)
      (h : j%4=i%4) : g.pure i (a-b) := by
    rw [sub_eq_add_neg]
    exact g.add ha (g.neg (g.period h hb))
  have h2 : g.pure 0 (2:R) := num 2
  have h3 : g.pure 0 (3:R) := num 3
  have h4 : g.pure 0 (4:R) := num 4
  have h8 : g.pure 0 (8:R) := num 8
  have h30 : g.pure 2 (top30 V W) :=
    g.period (by decide) (plus (g.mul h3 (hv 6)) (g.mul h2 (hw 2)) (by decide))
  have h29 : g.pure 1 (top29 V W) :=
    g.period (by decide) (plus (g.mul h3 (hv 5)) (g.mul h2 (hw 1)) (by decide))
  have hx : g.pure 0 (sevenX V W) :=
    g.period (by decide) (minus (g.mul h30 (hv 6)) (g.mul h4 (hv 4)) (by decide))
  have hO : g.pure 3 (sevenO V W O) :=
    g.period (by decide) (minus (minus (g.mul h4 (ho 7)) (g.mul h30 (ho 9)) (by decide))
      (g.mul h29 (ho 10)) (by decide))
  have hA : g.pure 2 (sevenA T V W P) :=
    g.period (by decide) (plus (minus (g.mul (hv 6) (hp 8)) (hp 6) (by decide))
      (g.mul (hp 11) (minus (minus (ht 7) (g.mul (hw 1) (hv 6)) (by decide))
        (g.mul (ht 10) (hv 5)) (by decide))) (by decide))
  have hB : g.pure 1 (sevenB T V W P) :=
    g.period (by decide) (plus (minus (minus (g.mul (hv 5) (hp 8)) (hp 5) (by decide))
        (g.mul (hw 2) (hp 7)) (by decide))
      (g.mul (hp 11) (minus (minus (ht 6) (g.mul (hw 0) (hv 6)) (by decide))
        (g.mul (ht 9) (hv 5)) (by decide))) (by decide))
  have hps : g.pure 2 (p*s) := g.mul hπ hs
  have hpr : g.pure 1 (p*r) := g.mul hπ hr
  have h1 := (pair_aux_grade g ht hv hw hp hl hps hpr).1
  have hb := minus (plus
      (g.mul hps (minus (hp 7) (g.mul (hp 11) (ht 8)) (by decide)))
      (g.mul hpr (minus (hp 8) (g.mul (hp 11) (ht 9)) (by decide))) (by decide)) hB (by decide)
  have ha := minus (minus
      (g.mul hps (minus (hp 8) (g.mul (ht 9) (hp 11)) (by decide)))
      (g.mul (g.mul hpr (hw 2)) (hp 11)) (by decide)) hA (by decide)
  have hlin : g.pure 3 (sevenLin T V W P (p*s) (p*r)) :=
    g.period (by decide) (plus (plus (g.mul h4 (h1 7)) (g.mul h30 hb) (by decide))
      (g.mul h29 ha) (by decide))
  have hss : g.pure 0 (s^2) := by rw [pow_two];exact g.period (by decide) (g.mul hs hs)
  have hrr : g.pure 2 (r^2) := by rw [pow_two];exact g.mul hr hr
  refine ⟨hx,hO,hlin,?_⟩
  have u := plus
    (g.mul (g.mul h4 hss) (minus (hv 3) (ht 7) (by decide)))
    (g.mul (g.mul (g.mul h8 hs) hr) (hv 4)) (by decide)
  have v := plus u (g.mul (g.mul h4 hrr) (hv 5)) (by decide)
  have w := plus v (g.mul h30 (minus (g.mul (hw 1) hss)
    (g.mul (g.mul (g.mul h2 (hv 6)) hs) hr) (by decide))) (by decide)
  exact plus w (g.mul h29 (minus (g.mul (hw 2) hss) hrr (by decide))) (by decide)

#print axioms seven_aux_grade
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000


variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem seventh_scalar (p t c A B f g s r e J h x u v w : DualNumber K)
    (hp : p.snd=0) (ht : t.snd=0) (hc : c.snd=0)
    (ha : A.snd=0) (hb : B.fst=0) (hs : s.snd=0) (hr : r.fst=0) (he : e.fst=0)
    (hrow : 0=t^2*(6*e-2*J-3*(A*g+B*f)-2*(A*r+B*s)-8*p*(f*r+g*s))-
      4*c*h+c*e*x+u+t*v+t^2*p^2*w) :
    0=t.fst^2*(6*e.snd-2*J.snd-3*(A.fst*g.snd+B.snd*f.fst)-
      2*(A.fst*r.snd+B.snd*s.fst)-8*p.fst*(f.fst*r.snd+g.snd*s.fst))-
      4*c.fst*h.snd+c.fst*e.snd*x.fst+u.snd+t.fst*v.snd+t.fst^2*p.fst^2*w.snd := by
  have hu := congrArg TrivSqZeroExt.snd hrow
  simp only [pow_two,TrivSqZeroExt.snd_zero,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sub,
    show ∀ a b : DualNumber K, (a*b).snd=a.fst*b.snd+a.snd*b.fst from fun _ _ => rfl,
    show ∀ a b : DualNumber K, (a*b).fst=a.fst*b.fst from fun _ _ => rfl,
    show (2:DualNumber K).fst=(2:K) from rfl,show (2:DualNumber K).snd=0 from rfl,
    show (3:DualNumber K).fst=(3:K) from rfl,show (3:DualNumber K).snd=0 from rfl,
    show (4:DualNumber K).fst=(4:K) from rfl,show (4:DualNumber K).snd=0 from rfl,
    show (6:DualNumber K).fst=(6:K) from rfl,show (6:DualNumber K).snd=0 from rfl,
    show (8:DualNumber K).fst=(8:K) from rfl,show (8:DualNumber K).snd=0 from rfl,
    hp,ht,hc,ha,hb,hs,hr,he,zero_mul,mul_zero,zero_add,add_zero] at hu
  linear_combination hu

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

omit [CharZero K] in
theorem small_seventh (t c μ A B a b x y z : K)
    (ht : 1<v t) (hc : v t<v c) (hp : v (t/c)≤v μ) (hs : v (c/t^2)≤v μ)
    (hAB : (v μ)^2*(v a*v b)≤v A*v B)
    (hx : v x≤v a*v b) (hy : v y≤v a*v b) (hz : v z≤v a*v b) :
    v (x/t^2 + y/t +(t/c)^2*z) ≤ v A*v B := by
  have ht' := (_root_.map_ne_zero v).mp (zero_lt_one.trans ht).ne'
  have hc' := (_root_.map_ne_zero v).mp (zero_lt_one.trans (ht.trans hc)).ne'
  have hv : v (t⁻¹) ≤ (v μ)^2 := by
    rw [show t⁻¹=t/c*(c/t^2) by field_simp,map_mul,pow_two (v μ)]
    exact mul_le_mul hp hs zero_le zero_le
  apply v.map_add_le
  · apply v.map_add_le
    · rw [div_eq_mul_inv,←inv_pow,mul_comm,map_mul,map_pow]
      have h : v (t⁻¹) < 1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ ht
      have h2 : (v (t⁻¹))^2 ≤ (v μ)^2 := by
        rw [pow_two (v (t⁻¹))]
        exact (mul_le_of_le_one_right zero_le h.le).trans hv
      exact (mul_le_mul h2 hx zero_le zero_le).trans hAB
    rw [div_eq_mul_inv,mul_comm,map_mul]
    exact (mul_le_mul hv hy zero_le zero_le).trans hAB
  rw [map_mul,map_pow]
  exact (mul_le_mul (pow_le_pow_left₀ zero_le hp 2) hz zero_le zero_le).trans hAB

#print axioms small_seventh
#print axioms seventh_scalar
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
