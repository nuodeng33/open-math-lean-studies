import FirstPeakOcticJetDepthTwo
import FirstPeakOcticJetDepthRead
import FirstPeakOcticJetVerticalRegularHigh

/-! Move the evaluation point along the free high coordinate. The deep face projects all three high rows to fixed polynomials in this coordinate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {y : K[X]} {w : RowInput K} {ρ a b x : K}

omit [CharZero K] in
theorem compare_slot {p : A} {u s : K} {q : ResidueField A}
    (hc : CenteredAtZero A.valuation)
    (hu : A.subtype p=54*u) (hq : residue A p=54*q)
    (e : A.valuation (s-u)<1) : reads A s q := by
  have g : reads A (A.subtype p) (residue A p) := read_scalar (A:=A) p
  rw [hu,hq] at g
  have t : A.valuation 54=1 := by simpa using hc.integer_unit 54 (by decide)
  have l : A.valuation (54*s-54*u)<1 := by
    rw [←mul_sub,map_mul,t,one_mul]
    exact e
  have h := take_row l g t
  rw [mul_div_cancel_left₀ _ (by norm_num : (54 : ResidueField A)≠0)] at h
  exact h

namespace Data
variable (D : Data A y w ρ a b x) (hc : CenteredAtZero A.valuation)
include D hc
theorem point {z : K} (hz : A.valuation z≤1) :
    let Z := red A z
    reads A (InverseX.high y w z/(a*b)) 0 ∧
    reads A ((sixth y w a).eval z) (-40+Z*(-60+Z*(-40+Z*(-8)))) ∧
    reads A ((thirdLine y w a b).eval z) (400+Z*(600+Z*(400+Z*80))) := by
  let m := D.basis
  let q := view y w a b z
  let t := reduce A q
  have i := D.bound.fit
  have j : Integral A q := ⟨hz,i.it,i.ic,i.iv,i.iu,i.ia,i.iF,i.iS,i.ib,
    i.ig,i.ir,i.iN,i.iP,i.iQ,i.iL,i.iZ⟩
  have h : Basis A y (trialX w z) ρ a b :=
    ⟨m.powers,m.sizes,m.ea,m.eb,m.ef,m.eg,m.es,m.er⟩
  have n : A.valuation (0:K)≤1 := by rw [map_zero];exact zero_le
  have v := PoleC.sample_error hc h D.model.center D.hd hz n n n
  have ua : t.a=1 := by
    change red A (view y w a b x).a=1
    rw [D.units.1,red_one]
  have ub : t.b=1 := by
    change red A (view y w a b x).b=1
    rw [D.units.2,red_one]
  have un : t.v=1 := red_one A
  have uz : t.u=0 := red_zero A
  have xx : t.x=red A z := rfl
  have k : FarLimit t (red A (η y w/(a*b))) := D.far
  obtain ⟨_,_,zf,zg,zr,zs,_,zp,zq,zl,l⟩ := k
  have lo : Paired.h0 t=0 := by
    rw [Paired.h0,l,ua,ub,zf,zg,zp,zq,zl]
    ring
  have m1 : Paired.h1 t= -40+red A z*(-60+red A z*(-40+red A z*(-8))) := by
    simp only [Paired.h1,ua,zf,zs,zp,zq,un,xx]
    ring
  have m3 : Paired.h3 t=400+red A z*(600+red A z*(400+red A z*80)) := by
    simp only [Paired.h3,l,ua,ub,zf,zg,zr,zs,zp,zq,zl,un,uz,xx]
    ring
  obtain ⟨s1,s3⟩ := Depth.sampled D.model.center w a b z
  dsimp only
  rw [←s1,←s3,←m1,←m3]
  refine ⟨?_,?_,?_⟩
  · have hi := link0 A.subtype (integralPoint q j)
    have low := link0 (residue A) (integralPoint q j)
    rw [up] at hi
    rw [down,show Paired.h0 (reduce A q)=0 from lo] at low
    exact compare_slot hc hi low (v 0)
  · have hi := link1 A.subtype (integralPoint q j)
    have low := link1 (residue A) (integralPoint q j)
    rw [up] at hi
    rw [down] at low
    exact compare_slot hc hi low (v 1)
  have hi := link3 A.subtype (integralPoint q j)
  have low := link3 (residue A) (integralPoint q j)
  rw [up] at hi
  rw [down] at low
  exact compare_slot hc hi low (v 3)

#print axioms compare_slot
#print axioms point
end Data
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Four integral samples recover the four residue coefficients of an exact cubic. All divisions are by nonzero integers in residue characteristic zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] {A : ValuationSubring K}

theorem reads_difference {u : K} {q : ResidueField A} {p : A}
    (g : reads A u q) (h : residue A p=q) :
    A.valuation (u-A.subtype p)<1 := by
  have s := g.sub (read_scalar p)
  rw [h,sub_self] at s
  exact (red_vanish s.1).mp s.2

variable [CharZero K] [Algebra PencilField K] (hc : CenteredAtZero A.valuation)

include hc in
omit [CharZero K] in
theorem recover_cubic (p q : Cubic K)
    (h : ∀ z : K, A.valuation z≤1 → A.valuation (p.eval z-q.eval z)<1) :
    A.valuation (p.c0-q.c0)<1 ∧ A.valuation (p.c1-q.c1)<1 ∧
    A.valuation (p.c2-q.c2)<1 ∧ A.valuation (p.c3-q.c3)<1 := by
  let v := A.valuation
  have vu : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have vw : v 6=1 := by simpa using hc.integer_unit 6 (by decide)
  have n := h 0 (by rw [map_zero];exact zero_le)
  have a := h 1 (map_one _).le
  have b := h (-1) (by rw [v.map_neg];exact (map_one _).le)
  have c := h 2 vu.le
  have d := v.map_sub_lt (v.map_add_lt a b) (v.map_add_lt n n)
  have dd : v (p.c2-q.c2)<1 := by
    rw [show (p.eval 1-q.eval 1)+(p.eval (-1)-q.eval (-1))-
        ((p.eval 0-q.eval 0)+(p.eval 0-q.eval 0))=2*(p.c2-q.c2) by
        unfold Cubic.eval;ring,map_mul,vu,one_mul] at d
    exact d
  have e := v.map_sub_lt (v.map_sub_lt (v.map_add_lt c n) (v.map_add_lt a a))
    (v.map_add_lt dd dd)
  have ee : v (p.c3-q.c3)<1 := by
    rw [show (p.eval 2-q.eval 2)+(p.eval 0-q.eval 0)-((p.eval 1-q.eval 1)+
        (p.eval 1-q.eval 1))-((p.c2-q.c2)+(p.c2-q.c2))=6*(p.c3-q.c3) by
        unfold Cubic.eval;ring,map_mul,vw,one_mul] at e
    exact e
  have f := v.map_sub_lt (v.map_sub_lt a n) (v.map_add_lt dd ee)
  rw [show p.eval 1-q.eval 1-(p.eval 0-q.eval 0)-((p.c2-q.c2)+(p.c3-q.c3))=
      p.c1-q.c1 by unfold Cubic.eval;ring] at f
  simp only [Cubic.eval,zero_mul,add_zero] at n
  exact ⟨n,f,dd,ee⟩

variable [CharZero (ResidueField A)] {y : K[X]} {w : RowInput K} {ρ a b x : K}

theorem Data.cubics (D : Data A y w ρ a b x) (hc : CenteredAtZero A.valuation) :
    let p := sixth y w a
    let q := thirdLine y w a b
    let v := A.valuation
    v (InverseX.h0 y w/(a*b))<1 ∧
    (v (p.c0-(-40))<1 ∧ v (p.c1-(-60))<1 ∧ v (p.c2-(-40))<1 ∧ v (p.c3-(-8))<1) ∧
    (v (q.c0-400)<1 ∧ v (q.c1-600)<1 ∧ v (q.c2-400)<1 ∧ v (q.c3-80)<1) := by
  refine ⟨?_,recover_cubic hc _ ⟨-40,-60,-40,-8⟩ ?_,
    recover_cubic hc _ ⟨400,600,400,80⟩ ?_⟩
  · have e := (D.point hc (z:=0) (by rw [map_zero];exact zero_le)).1
    have t : InverseX.high y w 0=InverseX.h0 y w := by
      linear_combination InverseX.evaluate D.model.center w 0/6
    rw [t] at e
    exact (red_vanish e.1).mp e.2
  · intro z h
    let Z := liftTo A z h
    have g := (D.point hc h).2.1
    have e := reads_difference (p:= -40+Z*(-60+Z*(-40+Z*(-8)))) g (by
      simp only [map_add,map_mul,map_neg,map_ofNat,show residue A Z=red A z from (red_of Z).symm])
    simp only [map_add,map_mul,map_neg,map_ofNat] at e
    exact e
  intro z h
  let Z := liftTo A z h
  have g := (D.point hc h).2.2
  have e := reads_difference (p:=400+Z*(600+Z*(400+Z*80))) g (by
    simp only [map_add,map_mul,map_ofNat,show residue A Z=red A z from (red_of Z).symm])
  simp only [map_add,map_mul,map_ofNat] at e
  exact e

#print axioms reads_difference
#print axioms recover_cubic
#print axioms Data.cubics
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
