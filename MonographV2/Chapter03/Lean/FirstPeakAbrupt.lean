import FirstPeakLimits

/-! Exclude a displacement larger than the quartic when b or G is a unit. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {Y : K[X]} {w : RowInput K} {z : K} (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (m : Lens A w z) (ht : A.valuation (z*w.t)<1)
    (unit : A.valuation (z*w.s)=1 ∨ A.valuation (z*w.r)=1)
include h hc m ht unit

theorem abrupt_limits : A.valuation (z*w.c)≤1 ∧ red A (z*w.s)≠0 ∧
    red A (z*w.r)=0 ∧ red A w.b=0 := by
  have u := upper h hc m
  have k := (h.all_integral hc).2.1 6
  have b := active m u k (h.p11 hc) unit
  obtain ⟨s,r,x⟩ := first_limit m u k (h.p11 hc) unit ht
  have l := west h
  have f : 3*red A w.b=0 := l.symm.trans x
  exact ⟨b,s,r,(mul_eq_zero.mp f).resolve_left (by norm_num)⟩

omit ht unit in
theorem divide_row (c : A.valuation (z*w.c)≤1) (i : ℕ)
    (hi : i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    let d := originalDiv Y w
    let y := monomialDiv A Y w
    let t := z*w.t
    let s := z*w.s
    let r := z*w.r
    ∃ b, cut d.V i (cube d.W t s r)=z*b ∧
      reads A b (cut y.V i (bottom y 0 (red A t) (red A s) (red A r))+
        red A (z*w.c)*cut y.V i (column y 0 (red A t) (red A s) (red A r))) := by
  obtain ⟨x,y,_⟩ := read_rows h hc z _ _ _ m.small m.t m.s m.r i
  refine ⟨_,?_,x.add ((reads.of_le c).mul y)⟩
  rw [normalized h z i hi]
  ring

theorem abrupt_contradiction (pivot : red A w.b≠0 ∨ red A w.g≠0) : False := by
  obtain ⟨c,s,r,b⟩ := abrupt_limits h hc m ht unit
  have g := pivot.resolve_left (not_not.mpr b)
  let d := originalDiv Y w
  have hv : Centered d.V 8 := v_top h.center (section_center Y w)
  have hw : Centered d.W 4 := w_top h.center (section_center Y w)
  obtain ⟨_,a,e,_⟩ := cube_slots hv hw (z*w.t) (z*w.s) (z*w.r)
  obtain ⟨b6,q6,u6⟩ := divide_row h hc m c 6 (by decide)
  obtain ⟨b5,q5,u5⟩ := divide_row h hc m c 5 (by decide)
  rw [a] at q6
  rw [e] at q5
  obtain ⟨_,v,w',_⟩ := h.all_integral hc
  have v0 (i : ℕ) := reads.of_le (v i)
  have w0 (i : ℕ) := reads.of_le (w' i)
  have r6 := (((reads.of_le m.s).twice).add (reads.of_le m.s)).sub
    ((reads.of_lt ht).mul ((v0 6).sub (w0 2).twice))
  have r5 := (((reads.of_le m.r).twice).add (reads.of_le m.r)).sub
    ((reads.of_lt ht).mul ((v0 5).sub (w0 1).twice))
  have three (x : K) : 2*x+x=3*x := by ring
  rw [three,zero_mul,sub_zero,show 2*red A (z*w.s)+red A (z*w.s)=3*red A (z*w.s) by ring] at r6
  rw [three,r,zero_mul,mul_zero,zero_add,sub_zero] at r5
  have k6 := unit_read r6 (mul_ne_zero (by norm_num) s)
  have k5 := (red_vanish r5.1).mp r5.2
  let y := shadow A w 0 0 0 0
  let p := red A (entry Y w)
  have yb : y.b=0 := b
  obtain ⟨_,v,_,l⟩ := Head.edges y p
  have m3 := (Head.subsidiary y p).1
  rw [yb,mul_zero] at v m3 l
  obtain ⟨q,j⟩ := abrupt (zone y p) v m3 l (red A (z*w.s))
  rw [(red_vanish m.t).mpr ht,r,monomialDiv,q,j,mul_zero,add_zero] at u5
  have k : A.valuation b5=1 := unit_read u5
    (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 s)) g)
  change A.valuation (3*(z*w.s)-z*w.t*(d.V.coeff 6-2*d.W.coeff 2))=1 at k6
  change A.valuation (3*(z*w.r)-z*w.t*(d.V.coeff 5-2*d.W.coeff 1))<1 at k5
  have a6 := congrArg A.valuation q6
  rw [map_mul,map_mul,k6,mul_one] at a6
  have a5 := congrArg A.valuation q5
  rw [map_mul,map_mul,k,mul_one] at a5
  have bound := a6.trans_le (mul_le_of_le_one_right zero_le u6.1)
  have pos : 0<A.valuation ((z*w.t)^2) := by
    by_contra! z0
    rw [le_antisymm z0 zero_le,zero_mul] at a5
    exact A.valuation.ne_zero_iff.mpr m.nz a5.symm
  exact (not_lt_of_ge bound) (by
    have e' := mul_lt_mul_of_pos_left k5 pos
    rwa [a5,mul_one] at e')

#print axioms abrupt_limits
#print axioms divide_row
#print axioms abrupt_contradiction
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
