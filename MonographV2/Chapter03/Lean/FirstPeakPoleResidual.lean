import FirstPeakRead
import FirstPeakCorner
import FirstPeakHead

/-! Residual evaluations at an independent prefix for the original first division. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Model
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {Y : K[X]} {w : RowInput K} (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
include h hc

theorem read_auxiliary :
    let z := shadow A w 0 0 0 0
    let d := trial (X^32) z (red A (entry Y w))
    reads A ((Y%ₘsectionT Y w).coeff 11) ((d.Y%ₘd.T).coeff 11) ∧
      reads A (Constant.J Y w) d.J ∧ reads A (hOf Y (sectionT Y w)) d.H := by
  let _ : Algebra ℚ A := ringStructure hc
  let p := liftTo A (entry Y w) (h.p11 hc)
  let a := h.overW 0 0 0 0
  let t := prefixT h.overY a p
  have ht : Centered t 12 := prefix_top _ _ _
  have up : t.map A.subtype=sectionT Y w := by
    have z := prefix_map (rat A.subtype) h.overY_top a p
    change t.map A.subtype=prefixT (h.overY.map A.subtype) (mapInput (rat A.subtype) a)
      (entry Y w) at z
    unfold a at z
    rw [h.overY_up,h.overW_up,original_prefix h.center] at z
    exact z
  have down : t.map (residue A)=prefixT (X^32) (shadow A w 0 0 0 0)
      (red A (entry Y w)) := by
    have z := prefix_map (rat (residue A)) h.overY_top a p
    change t.map (residue A)=prefixT (h.overY.map (residue A))
      (mapInput (rat (residue A)) a) (residue A p) at z
    unfold a at z
    rw [h.overY_down,h.overW_down,←red_of] at z
    exact z
  have o := read_polynomial (h.overY%ₘt) 11
  rw [map_modByMonic _ ht.monic,map_modByMonic _ ht.monic,h.overY_up,h.overY_down,up,down] at o
  obtain ⟨m,n,l,_⟩ := h.read_columns hc
  have j := ((l 3).sub ((n 2).mul (reads.of_le h.g))).sub ((n 1).mul (reads.of_le h.f))
  have a' := (((m 3).sub ((m 6).mul (n 1))).sub ((m 5).mul (n 2))).add ((n 2).twice.mul (n 1))
  exact ⟨o,j,a'⟩

theorem read_ninth (ha : A.valuation w.a<1) (hb : w.b=1)
    (hp : A.valuation (entry Y w)<1) :
    reads A ((Y%ₘsectionT Y w).coeff 11) (Head.corner (shadow A w w.t 0 w.s w.r)) ∧
      reads A (Constant.J Y w) (-20) ∧ reads A (hOf Y (sectionT Y w)) 0 := by
  let z := shadow A w 0 0 0 0
  have a : z.a=0 := (red_vanish h.a).mpr ha
  have b : z.b=1 := by change red A w.b=1;rw [hb,red_one]
  obtain ⟨o,j,k⟩ := h.read_auxiliary hc
  rw [(red_vanish hp.le).mpr hp] at o j k
  obtain ⟨e,f,_⟩ := Head.main z 0
  norm_num [a,b] at e f
  change reads A (Constant.J Y w) (trial (X^32) z 0).J at j
  change reads A (hOf Y (sectionT Y w)) (trial (X^32) z 0).H at k
  rw [f] at j
  rw [e] at k
  exact ⟨o,j,k⟩

#print axioms read_auxiliary
#print axioms read_ninth
end Model
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
