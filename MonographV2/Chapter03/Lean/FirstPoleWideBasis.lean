import FirstPoleWideFront
import FirstPoleInputs
import FirstPoleFinite
import FirstPoleQRead

/-! Keep the original nonlinear quotient, with the true common odd scale. At a large constant ratio the projection correction still vanishes after multiplication by the ratio and the inverse quartic parameter. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section

def row (ω : K) (Y T : K[X]) (s r : K) (i : ℕ) : CubicRow K :=
  let V := vOf Y T
  let U := wbar V (wOf Y T)
  let Q := Y/ₘT
  let d := ω^(i%2)
  ⟨(shiftR0 Q V).coeff i/d,((shiftR1 Q V U).coeff i-shiftLin s r U i)/d,
    (shiftR2 Q V U).coeff i/d,(shiftR3 Q V U).coeff i/d,
    minorF ω (lOf Y T) (pOf Y T) i,0⟩

theorem row_equation [CharZero K] (ω : K) (x : AffineB.Labels K) (i : ℕ) (hi : low i) :
    let w := origInput x
    let Y := AffineB.F x
    (row ω Y (sectionT Y w) w.s w.r i).equation w.x 0 w.u := by
  intro w Y
  dsimp only [row,CubicRow.equation,CubicRow.run,minorF]
  have e := cubic_raw x i hi
  dsimp only at e
  linear_combination -e/ω^(i%2)

variable {A : ValuationSubring K} {ω z : K} {Y T : K[X]} {t c s r : K}
variable (h : Window A ω T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T) (Y%ₘT) t c s r z)
include h

theorem Window.row_integral (hy : Centered Y 32) (ht : Centered T 12)
    (gy : (parityGrade A.valuation (A.valuation ω)).Good Y)
    (hs : A.valuation s≤1) (hr : A.valuation r≤A.valuation ω)
    (hp : view A ω (pOf Y T) 11=0) (i : ℕ) (hi : low i) :
    (row ω Y T s r i).Integral A := by
  let g := parityGrade A.valuation (A.valuation ω)
  obtain ⟨a,b,d,e,u⟩ := graded_four g hy ht gy h.good.t h.good.v0 h.good.w
  have sx : g.pure 2 s := ⟨hs,fun k => False.elim (by omega)⟩
  have rx : g.pure 1 r := ⟨hr.trans h.small.le,fun _ => hr⟩
  have sh := graded_shift g sx rx u i hi
  have b' := g.add (b i) (g.neg sh)
  rw [←sub_eq_add_neg] at b'
  exact ⟨rescale_le h.ne (a i),rescale_le h.ne b',rescale_le h.ne (d i),rescale_le h.ne (e i),
    (h.read_minor hp i).1,(map_zero _).le.trans zero_le⟩

theorem Window.row_entry (hy : Centered Y 32) (ht : Centered T 12)
    (p10 : (pOf Y T).coeff 10=0) (p9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (hp : view A ω (pOf Y T) 11=0) (i : ℕ) (hi : low i) :
    red A (row ω Y T s r i).q=entry (view A ω (vOf Y T)) (view A ω (pOf Y T)) i := by
  let V := vOf Y T
  let P := pOf Y T
  let d := ω^(i%2)
  have e := reads.odd (i:=11) h.ne h.good.p (by decide)
  have sm : A.valuation (P.coeff 11/ω)<1 := (red_vanish e.1).mp (e.2.trans hp)
  have m : A.valuation (P.coeff 11/d)<1 := by
    unfold d
    rcases Nat.mod_two_eq_zero_or_one i with a|a
    · rw [a,pow_zero,div_one]
      exact ((h.good.p 11).2 (by decide)).trans_lt h.small
    rw [a,pow_one]
    exact sm
  have co := A.valuation.map_sub_le (h.good.v0 (i-3)).1
    (Six.times_bounded A.valuation (h.good.v0 5).1 (h.good.v0 i).1)
  have n := (h.read_entry i).sub ((reads.of_lt m).mul (reads.of_le co))
  rw [zero_mul,sub_zero] at n
  have q := slot_R0 hy ht p10 p9 i (by unfold low at hi;omega)
  have eq : (row ω Y T s r i).q = readP ω V P i-
      P.coeff 11/d*(V.coeff (i-3)-V.coeff 5*V.coeff i) := by
    change (shiftR0 (Y/ₘT) V).coeff i/d=_
    unfold V P d
    rw [q,readP,cut]
    ring
  rw [eq]
  exact n.2

theorem Window.small_correction (hy : Centered Y 32) (ht : Centered T 12)
    (p10 : (pOf Y T).coeff 10=0) (p9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    {q : K} (hp : A.valuation (q*(pOf Y T).coeff 11/ω)<1) (i : ℕ) (hi : low i) :
    A.valuation (q*z*((row ω Y T s r i).q-readP ω (vOf Y T) (pOf Y T) i))<1 := by
  let V := vOf Y T
  let P := pOf Y T
  let d := ω^(i%2)
  have sm : A.valuation (q*P.coeff 11/d)<1 := by
    unfold d
    rcases Nat.mod_two_eq_zero_or_one i with a|a
    · rw [a,pow_zero,div_one]
      exact (strict_odd h.ne (reads.of_lt hp)).trans h.small
    rw [a,pow_one]
    exact hp
  have u := slot_R0 hy ht p10 p9 i (by unfold low at hi;omega)
  have e : q*z*((row ω Y T s r i).q-readP ω V P i)=
      q*P.coeff 11/d*(z*(V.coeff 5*V.coeff i-V.coeff (i-3))) := by
    change q*z*((shiftR0 (Y/ₘT) V).coeff i/d-readP ω V P i)=_
    unfold V P d
    rw [u,readP,cut]
    ring
  have y := A.valuation.map_sub_le (Six.times_bounded A.valuation
    (h.good.v0 5).1 (h.good.v0 i).1) (h.good.v0 (i-3)).1
  rw [e,map_mul]
  exact (mul_le_of_le_one_right zero_le (Six.times_bounded A.valuation h.tiny.le y)).trans_lt sm

#print axioms Window.small_correction
#print axioms row_equation
#print axioms Window.row_integral
#print axioms Window.row_entry
end

section

variable {A : ValuationSubring K} {q z x y u v d e f g a b P Q : K}
variable {X Y D E : ResidueField A}

theorem rule_minor (hx : reads A x X) (hy : reads A y Y)
    (hd : reads A d D) (he : reads A e E)
    (hu : A.valuation u≤1) (hv : A.valuation v≤1) (hz : A.valuation z<1)
    (hP : A.valuation (q*z*(x-P))<1) (hQ : A.valuation (q*z*(y-Q))<1)
    (source : x*g=y*f)
    (r : d=2*q*f+q*z*P+z*u) (s : e=2*q*g+q*z*Q+z*v) :
    X*E=Y*D := by
  have p := (reads.of_lt hP).sub ((reads.of_lt hz).mul (reads.of_le hu))
  have l := (reads.of_lt hQ).sub ((reads.of_lt hz).mul (reads.of_le hv))
  have small := (hy.mul p).sub (hx.mul l)
  have zero := (hx.mul he).sub (hy.mul hd)
  have eq : x*e-y*d = y*(q*z*(x-P)-z*u)-x*(q*z*(y-Q)-z*v) := by
    rw [r,s]
    linear_combination 2*q*source
  have h := zero.2
  rw [eq,small.2] at h
  simp only [zero_mul,mul_zero,sub_zero] at h
  exact sub_eq_zero.mp h.symm

theorem coefficient_suppressed (hx : A.valuation x≤1)
    (hl : A.valuation a<1) : A.valuation (a*x)<1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le hx).trans_lt hl

theorem input_minor {r k : CubicRow K} {α β : K}
    (e : r.equation α 0 β) (m : k.equation α 0 β) :
    r.run α*k.z=k.run α*r.z := by
  unfold CubicRow.equation at e m
  linear_combination k.z*e-r.z*m

theorem perturbation {r : CubicRow K} {α : K}
    (h : r.Integral A) (ha : A.valuation α≤1) (hb : A.valuation (q*z*α)<1)
    (hc : A.valuation (q*z*(r.q-P))<1) :
    A.valuation (q*z*(r.run α-P))<1 := by
  have t := A.valuation.map_add_le h.m (Six.times_bounded A.valuation ha
    (A.valuation.map_add_le h.n (Six.times_bounded A.valuation ha h.e)))
  rw [show q*z*(r.run α-P) = q*z*(r.q-P)+q*z*α*(r.m+α*(r.n+α*r.e)) by
    unfold CubicRow.run;ring]
  exact A.valuation.map_add_lt hc (coefficient_suppressed t hb)

theorem minor_linearity {κ B H a b c : ResidueField A}
    (t : κ≠0 ∨ B≠0 ∨ H≠0) (p : a*B=b*κ) (q : a*H=c*κ) (r : b*H=c*B) :
    ∃ d : ResidueField A, a=d*κ ∧ b=d*B ∧ c=d*H := by
  rcases t with k|k|k
  · refine ⟨a/κ,(div_mul_cancel₀ _ k).symm,?_,?_⟩
    · rw [div_mul_eq_mul_div,p,mul_div_cancel_right₀ _ k]
    rw [div_mul_eq_mul_div,q,mul_div_cancel_right₀ _ k]
  · refine ⟨b/B,?_,(div_mul_cancel₀ _ k).symm,?_⟩
    · rw [div_mul_eq_mul_div,←p,mul_div_cancel_right₀ _ k]
    rw [div_mul_eq_mul_div,r,mul_div_cancel_right₀ _ k]
  refine ⟨c/H,?_,?_,(div_mul_cancel₀ _ k).symm⟩
  · rw [div_mul_eq_mul_div,←q,mul_div_cancel_right₀ _ k]
  rw [div_mul_eq_mul_div,←r,mul_div_cancel_right₀ _ k]

#print axioms rule_minor
#print axioms input_minor
#print axioms perturbation
#print axioms minor_linearity
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
