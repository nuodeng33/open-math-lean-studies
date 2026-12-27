import FirstPeakTenthQuotient
import FirstPeakPoleRows
import FirstPeakTenthLinear
import FirstPeakCompact

/-! The first and third top equations keep both odd products integral at a pole in the constant. The quotient parameters are bounded on this entire locus. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open Quartic MF25.ReflectionSixthPacket Source
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {u : Γ} {T V W L P O : K[X]} {s r c t : K}

theorem odd_control (h : Top T V W L P O t c s r)
    (a : Quartic.Integral v u T V W L P O) (two : v 2=1) (ht : v t≤1) (hs : v s≤1) :
    v (c*P.coeff 11)≤max u (v r) ∧ v (c*r)≤max u (v r) := by
  let q := max u (v r)
  let p := P.coeff 11
  have left : u≤q := le_max_left _ _
  have right : v r≤q := le_max_right _ _
  have mul {a b : K} (x : v a≤1) (y : v b≤q) : v (a*b)≤q := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le x).trans y
  have rev {a b : K} (x : v a≤q) (y : v b≤1) : v (a*b)≤q := by
    rw [mul_comm]
    exact mul y x
  have n : v p≤q := ((a.p 11).2 (by decide)).trans left
  have p7 : v (P.coeff 7)≤q := ((a.p 7).2 (by decide)).trans left
  have k : v (W.coeff 2)≤1 := (a.w 2).1
  have l : v (W.coeff 1)≤q := ((a.w 1).2 (by decide)).trans left
  have t2 : v (t^2)≤1 := by rw [sq];exact Six.times_bounded _ ht ht
  have s2 : v (s^2)≤1 := by rw [sq];exact Six.times_bounded _ hs hs
  obtain ⟨i,_,j⟩ := h
  have cp : v (c*p)≤q := by
    rw [show c*p=O.coeff 11-t*(P.coeff 7-p*V.coeff 4)+s*p*W.coeff 2+2*s*r by
      unfold p;linear_combination i]
    exact v.map_add_le (v.map_add_le (v.map_sub_le (((a.o 11).2 (by decide)).trans left)
      (mul ht (v.map_sub_le p7 (rev n (a.v0 4).1)))) (rev (mul hs n) k))
      (mul (Six.times_bounded _ two.le hs) right)
  have term : v (V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
      p*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5))≤q :=
    v.map_add_le (v.map_sub_le (v.map_sub_le
      (rev (((a.v0 5).2 (by decide)).trans left) (a.p 8).1)
      (((a.p 5).2 (by decide)).trans left)) (mul k p7))
      (rev n (v.map_sub_le (v.map_sub_le (a.t 6).1
        (Six.times_bounded _ (a.w 0).1 (a.v0 6).1))
        (Six.times_bounded _ (a.t 9).1 (a.v0 5).1)))
  have cr : v (2*(c*r))≤q := by
    rw [show 2*(c*r)=V.coeff 6*(c*p)-O.coeff 9+t^2*L.coeff 5+W.coeff 1*s^2-
      2*V.coeff 6*s*r+s*(P.coeff 7-p*T.coeff 8)+r*P.coeff 8-
      t*(V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        p*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5))-r*p*T.coeff 9 by
        unfold p;linear_combination -j]
    exact v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_add_le (v.map_sub_le
      (v.map_add_le (v.map_add_le (v.map_sub_le (mul (a.v0 6).1 cp)
        (((a.o 9).2 (by decide)).trans left)) (mul t2 (((a.l 5).2 (by decide)).trans left)))
        (rev l s2))
      (mul (Six.times_bounded _ (Six.times_bounded _ two.le (a.v0 6).1) hs) right))
      (mul hs (v.map_sub_le p7 (rev n (a.t 8).1)))) (rev right (a.p 8).1))
      (mul ht term)) (rev (rev right (a.p 11).1) (a.t 9).1)
  rw [map_mul,two,one_mul] at cr
  exact ⟨cp,cr⟩

theorem constant_odd (h : Top T V W L P O t c s r)
    (a : Quartic.Integral v u T V W L P O) (two : v 2=1) (ht : v t≤1) (hs : v s≤1)
    (hc : 1<v c) (up : 0<u) :
    v r<u ∧ v (P.coeff 11)<u ∧ v (c*r)≤u ∧ v (c*P.coeff 11)≤u := by
  obtain ⟨x,y⟩ := odd_control h a two ht hs
  have q : v r<u := by
    by_contra! k
    rw [max_eq_right k,map_mul] at y
    exact y.not_gt (lt_mul_of_one_lt_left (up.trans_le k) hc)
  rw [max_eq_left q.le] at x y
  refine ⟨q,?_,y,x⟩
  by_contra! k
  rw [map_mul] at x
  exact x.not_gt (k.trans_lt (lt_mul_of_one_lt_left (up.trans_le k) hc))

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem constant_case (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (ho : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (a : (inputAt (original K σ) ρ).a=1)
    (b : A.valuation (inputAt (original K σ) ρ).b<1)
    (g : A.valuation (inputAt (original K σ) ρ).g<1)
    (t : A.valuation (inputAt (original K σ) ρ).t≤1)
    (c : 1<A.valuation (inputAt (original K σ) ρ).c) :
    let v := A.valuation
    let w := inputAt (original K σ) ρ
    let Y := targetAt (original K σ) ρ
    let u := max (v (Y.coeff 29)) (max (v w.b) (v w.g))
    v w.x≤1 ∧ v w.u≤1 ∧ v w.s<1 ∧ v w.r<u ∧ v (entry Y w)<u ∧
      v (w.c*w.r)≤u ∧ v (w.c*entry Y w)≤u := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨o,m⟩ := choose h hc b g
  have l := h.model hc
  obtain ⟨s,r⟩ := ten_small hc hs ho h a b g t
  have two : A.valuation 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have z := constant_odd (top l) (graded m l hc) two t s c (A.valuation.pos_iff.mpr m.nz)
  obtain ⟨u,f⟩ := quotient hc hs ho h a b g t (z.1.le.trans_eq (pivot m l hc).1)
  dsimp only
  rw [←(pivot m l hc).1]
  exact ⟨u,f,(red_vanish s).mp (l.pole_rows hc t s r c).1,z⟩

#print axioms odd_control
#print axioms constant_odd
#print axioms constant_case
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! On an original tenth unit with bounded quartic, only the constant shift can still have a pole. The odd bound on r is expressed without the auxiliary prefix. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {q : FirstPlaces} {σ : FirstEmb K} {ρ : K}

theorem bounded (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (ho : Odd (firstInertia q))
    (h : Passage A.valuation (original K σ) ρ)
    (a : (inputAt (original K σ) ρ).a=1)
    (b : A.valuation (inputAt (original K σ) ρ).b<1)
    (g : A.valuation (inputAt (original K σ) ρ).g<1)
    (t : A.valuation (inputAt (original K σ) ρ).t≤1) :
    let v := A.valuation
    let w := inputAt (original K σ) ρ
    let Y := targetAt (original K σ) ρ
    let u := max (v (Y.coeff 29)) (max (v w.b) (v w.g))
    v w.s≤1 ∧ v w.r≤u ∧ v w.x≤1 ∧ v w.u≤1 ∧ (Compact v w ↔ v w.c≤1) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let w := inputAt (original K σ) ρ
  let Y := targetAt (original K σ) ρ
  let v := A.valuation
  have k := h.model hc
  obtain ⟨o,m⟩ := choose h hc b g
  obtain ⟨s,r⟩ := ten_small hc hs ho h a b g t
  have size : v w.r≤v o := by
    rcases le_or_gt (v w.c) 1 with c|c
    · exact le_of_not_gt fun j => pure_linear m k hc t c s j a r
    have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
    exact (constant_odd (top k) (graded m k hc) two t s c (v.pos_iff.mpr m.nz)).1.le
  have vr : v w.r≤max (v (Y.coeff 29)) (max (v w.b) (v w.g)) :=
    size.trans_eq (pivot m k hc).1
  obtain ⟨x,y⟩ := quotient hc hs ho h a b g t vr
  refine ⟨s,vr,x,y,?_⟩
  rw [compact_iff]
  exact ⟨fun p => p.2.2.2.2.2.2.2.2.1,
    fun c => ⟨k.a,k.b,k.d,k.f,k.g,x,t,y,c,s,r⟩⟩

#print axioms bounded
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
