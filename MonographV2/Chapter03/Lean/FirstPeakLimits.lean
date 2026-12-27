import FirstPeakResidueAxes
import FirstPeakRatios
import FirstPeakNormalized

/-! Control of c/t and the two residue ratios when the quartic is largest. -/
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
    (m : Lens A w z) (ht : z*w.t=1)
omit [CharZero (ResidueField A)] [Algebra PencilField K] in
include h in
theorem west : red A ((wOf Y (sectionT Y w)).coeff 1)=3*red A w.b := by
  have e := (actual_second_H_constant h.center w).2.2.2.1
  have v := reads.of_le h.b
  have a := (v.twice.add v).sub (reads.of_lt (h.small ⟨29,by decide⟩))
  change reads A (2*w.b+w.b-Y.coeff 29) (2*red A w.b+red A w.b-0) at a
  rw [show 2*w.b+w.b=3*w.b by ring,←e] at a
  rw [a.2]
  ring

include h hc m ht

theorem thin_direction (hq : A.valuation (z^2*w.c)<1) :
    red A (z*w.s)= -8*red A w.a/3 ∧ red A (z*w.r)= -8*red A w.b/3 := by
  have a := tiny_cube h hc m hq 6 (by decide)
  have b := tiny_cube h hc m hq 5 (by decide)
  dsimp only at a b
  rw [ht,red_one] at a b
  exact tiny_direction (shadow A w 0 0 0 0) (red A (entry Y w)) _ _ ⟨a,b⟩

theorem thick (hq : 1≤A.valuation (z^2*w.c))
    (axis : (red A w.b=0 ∧ red A w.g≠0) ∨ (red A w.a=0 ∧ red A w.b=1)) : False := by
  have q : 1<A.valuation (z*w.c) := by
    by_contra! k
    have e := Six.small_times _ m.small k
    rw [←mul_assoc,←sq] at e
    exact hq.not_gt e
  obtain ⟨a,b,p⟩ := high_constant m (upper h hc m) ((h.all_integral hc).2.1 6) (h.p11 hc) q
  have hp : red A (entry Y w)=0 := by
    apply (red_vanish (h.p11 hc)).mpr
    rw [map_mul] at p
    exact (le_mul_of_one_le_left zero_le hq).trans_lt p
  apply thick_exclusion (shadow A w 0 0 0 0) (red A ((z^2*w.c)⁻¹)) axis
  intro d i hi
  have e := thick_cube h hc m hq i (by omega)
  dsimp only [monomialDiv] at e
  rw [ht,red_one,a,b,hp] at e
  exact e

theorem thin_ninth (hq : A.valuation (z^2*w.c)<1) (ha : red A w.a=0)
    (hb : red A w.b=1) : False := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  have u := upper h hc m
  have k := (h.all_integral hc).2.1 6
  obtain ⟨x,r⟩ := thin_direction h hc m ht hq
  rw [ha,mul_zero,zero_div] at x
  rw [hb,mul_one] at r
  have c : A.valuation (z*w.c)≤1 := by
    by_contra! e
    have g := (high_constant m u k (h.p11 hc) e).2.1
    rw [r] at g
    norm_num at g
  obtain ⟨ten,_,_⟩ := low_constant m u k (h.p11 hc) c
  rw [ht,red_one,x] at ten
  have eq : 0= -red A w.f+red A (z*w.r)^2 := by linear_combination -ten
  let p := liftTo A (entry Y w) (h.p11 hc)
  have ps := h.reduced_slope p rfl
  rw [←red_of] at ps
  have tag := Head.alternatives (shadow A w 0 0 0 0) (red A (entry Y w)) rfl ha hb ps
  have e := seventh h hc m c
  dsimp only at e
  rw [ht,red_one,x] at e
  exact ninth_limit (shadow A w 0 0 0 0) _ _ (red A (z*w.c)) ha hb r eq tag e

theorem thin_tenth (hq : A.valuation (z^2*w.c)<1) (ha : red A w.a=1)
    (hb : red A w.b=0) (hg : red A w.g≠0) : False := by
  have u := upper h hc m
  have k := (h.all_integral hc).2.1 6
  obtain ⟨x,r⟩ := thin_direction h hc m ht hq
  rw [hb,mul_zero,zero_div] at r
  rw [ha,mul_one] at x
  have c : A.valuation (z*w.c)≤1 := by
    by_contra! e
    have g := (high_constant m u k (h.p11 hc) e).1
    rw [x] at g
    norm_num at g
  obtain ⟨_,nine,_⟩ := low_constant m u k (h.p11 hc) c
  have l := west h
  change red A ((wOf Y (sectionT Y w)).coeff 1)=3*red A w.b at l
  rw [ht,red_one,r,l,hb] at nine
  exact hg (by linear_combination -nine)

#print axioms west
#print axioms thin_direction
#print axioms thick
#print axioms thin_ninth
#print axioms thin_tenth
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
