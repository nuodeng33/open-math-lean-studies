import FirstPeakLayerMap

/-! Specialize the rescaled rows over the same valuation ring as the independent prefix. -/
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
    {Y : K[X]} {w : RowInput K} (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
def originalDiv (Y : K[X]) (w : RowInput K) :=
  input Y (sectionT Y w) (stub w 0 0 0 0) (entry Y w)

def monomialDiv (A : ValuationSubring K) [CharZero (ResidueField A)] (Y : K[X]) (w : RowInput K) :=
  trial (X^32) (shadow A w 0 0 0 0) (red A (entry Y w))

include h hc in
theorem read_rows (z t s r : K) (hz : A.valuation z<1) (ht : A.valuation t≤1)
    (hs : A.valuation s≤1) (hr : A.valuation r≤1) (i : ℕ) :
    let a := originalDiv Y w
    let b := monomialDiv A Y w
    let f := red A
    reads A (cut a.V i (bottom a z t s r)) (cut b.V i (bottom b 0 (f t) (f s) (f r))) ∧
    reads A (cut a.V i (column a z t s r)) (cut b.V i (column b 0 (f t) (f s) (f r))) ∧
    reads A (cut a.V i (cube a.W t s r)) (cut b.V i (cube b.W (f t) (f s) (f r))) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let p := liftTo A (entry Y w) (h.p11 hc)
  let a := h.overW 0 0 0 0
  let d := trial h.overY a p
  have up : d.transport A.subtype=input Y (sectionT Y w) (stub w 0 0 0 0) (entry Y w) := by
    have z := trial_map (rat A.subtype) h.overY_top a p
    change d.transport A.subtype=trial (h.overY.map A.subtype) (mapInput (rat A.subtype) a)
      (entry Y w) at z
    unfold a at z
    rw [h.overY_up,h.overW_up,trial,original_prefix h.center] at z
    exact z
  have down : d.transport (residue A)=trial (X^32) (shadow A w 0 0 0 0)
      (red A (entry Y w)) := by
    have z := trial_map (rat (residue A)) h.overY_top a p
    change d.transport (residue A)=trial (h.overY.map (residue A))
      (mapInput (rat (residue A)) a) (residue A p) at z
    unfold a at z
    rw [h.overY_down,h.overW_down,←red_of] at z
    exact z
  have eq := lift_rows d h.overY_top (prefix_top h.overY a p) (liftTo A z hz.le)
    (liftTo A t ht) (liftTo A s hs) (liftTo A r hr) i
  dsimp only at eq
  have h0 : residue A (liftTo A z hz.le)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    exact hz
  rw [up,down,h0] at eq
  simp only [←red_of] at eq
  exact eq

#print axioms read_rows
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
