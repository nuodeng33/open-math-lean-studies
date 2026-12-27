import FirstPeakCubeSlots
import FirstPeakLayerRead
import FirstPeakHigh

/-! Exact and reduced rescaling of each of the four lower equations. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} {z : K} (h : Model A.valuation Y w)

include h in
theorem normalized (z : K) (i : ℕ) (hi : i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    let d := originalDiv Y w
    let u := z*w.t
    let s := z*w.s
    let r := z*w.r
    cut d.V i (cube d.W u s r) =
      z*cut d.V i (bottom d z u s r)+z^2*w.c*cut d.V i (column d z u s r) := by
  let T := sectionT Y w
  have ht : Centered T 12 := section_center Y w
  have e := scale_cut (T:=T) (lOf Y T) (pOf Y T) (Y%ₘT) z w.t w.c w.s w.r
    i (by omega) (v_top h.center ht) (w_top h.center ht)
  have a : cut (vOf Y T) i (main T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T)
      (Y%ₘT) w.t w.c w.s w.r)=0 := by
    rw [h.main_value]
    exact h.projected i (by omega)
  rw [a,mul_zero] at e
  have fix {x y f : K} (a : 0=x-y+f) : y=x+f := by linear_combination a
  exact fix e

variable [Algebra PencilField K] [CharZero (ResidueField A)]
    (hc : CenteredAtZero A.valuation) (m : Lens A w z)
include h hc m

theorem tiny_cube (hq : A.valuation (z^2*w.c)<1) (i : ℕ) (hi : i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    let d := monomialDiv A Y w
    cut d.V i (cube d.W (red A (z*w.t)) (red A (z*w.s)) (red A (z*w.r)))=0 := by
  obtain ⟨x,y,b⟩ := read_rows h hc z _ _ _ m.small m.t m.s m.r i
  have small := A.valuation.map_add_lt (Six.small_times _ m.small x.1) (Six.small_times _ hq y.1)
  rw [←normalized h z i hi] at small
  exact b.2.symm.trans ((red_vanish b.1).mpr small)

theorem seventh (hc' : A.valuation (z*w.c)≤1) :
    let d := monomialDiv A Y w
    let t := red A (z*w.t)
    let s := red A (z*w.s)
    let r := red A (z*w.r)
    cut d.V 7 (bottom d 0 t s r)+red A (z*w.c)*cut d.V 7 (column d 0 t s r)=0 := by
  let d := originalDiv Y w
  let b := cut d.V 7 (bottom d z (z*w.t) (z*w.s) (z*w.r))
  let a := cut d.V 7 (column d z (z*w.t) (z*w.s) (z*w.r))
  have e : cut d.V 7 (cube d.W (z*w.t) (z*w.s) (z*w.r))=z*b+z^2*w.c*a :=
    normalized h z 7 (by decide)
  have hv : Centered d.V 8 := v_top h.center (section_center Y w)
  have hw : Centered d.W 4 := w_top h.center (section_center Y w)
  rw [(cube_slots hv hw _ _ _).1] at e
  have f : b+z*w.c*a=0 := by
    apply (mul_eq_zero.mp (show z*(b+z*w.c*a)=0 by linear_combination -e)).resolve_left m.nz
  obtain ⟨x,y,_⟩ := read_rows h hc z _ _ _ m.small m.t m.s m.r 7
  have w0 := x.add ((reads.of_le hc').mul y)
  have g : A.valuation (b+z*w.c*a)<1 := by rw [f,map_zero];exact zero_lt_one
  exact w0.2.symm.trans ((red_vanish w0.1).mpr g)

theorem thick_cube (hq : 1≤A.valuation (z^2*w.c)) (i : ℕ) (hi : i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    let d := monomialDiv A Y w
    let t := red A (z*w.t)
    let s := red A (z*w.s)
    let r := red A (z*w.r)
    red A ((z^2*w.c)⁻¹)*cut d.V i (cube d.W t s r)=cut d.V i (column d 0 t s r) := by
  let q := z^2*w.c
  have nz : q≠0 := A.valuation.ne_zero_iff.mp (zero_lt_one.trans_le hq).ne'
  have q1 : A.valuation q⁻¹≤1 := by rw [map_inv₀];exact inv_le_one_of_one_le₀ hq
  obtain ⟨x,y,b⟩ := read_rows h hc z _ _ _ m.small m.t m.s m.r i
  have u := ((reads.of_le q1).mul b).sub y
  rw [←sub_eq_zero]
  refine u.2.symm.trans ((red_vanish u.1).mpr ?_)
  rw [normalized h z i hi,mul_add,←mul_assoc q⁻¹ (z^2*w.c),inv_mul_cancel₀ nz,
    one_mul,add_sub_cancel_right,map_mul]
  exact (mul_le_of_le_one_left zero_le q1).trans_lt (Six.small_times _ m.small x.1)

#print axioms normalized
#print axioms tiny_cube
#print axioms seventh
#print axioms thick_cube
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
