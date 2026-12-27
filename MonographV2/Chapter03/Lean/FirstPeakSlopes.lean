import FirstPeakTrace
import FirstPeakSlopeThird

/-! All seven affine slopes after reduction at an unbounded constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Model
variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    {Y : K[X]} {w : RowInput K}

theorem slope_all_small (h : Model v Y w) (hc : CenteredAtZero v)
    (ht : v w.t≤1) (hs : v w.s≤1) (hr : v w.r≤1) (hz : 1<v w.c)
    (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    v (coefficient (trial Y (stub w w.t 0 w.s w.r) (entry Y w)) i)<1 := by
  let T := sectionT Y w
  let V := vOf Y T
  let L := lOf Y T
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have hv : Centered V 8 := v_top h.center ok.cent
  have hl : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound h.center ok.cent))
      ok.L7 (by decide)
  have a : v (cut V i (delta V L (pOf Y T) w.t w.s w.r))<1 :=
    by
      by_cases q : i=3
      · subst i
        exact h.slope_three hc ht hs hr hz (h.slope_p hc ht hs hr hz)
      exact h.slope_small hc ht hs hr hz i (by omega)
  rw [delta_cut _ _ _ _ _ (by omega) hv hl] at a
  rw [trial,original_prefix h.center]
  exact a

variable {A : ValuationSubring K}

theorem slope_all [CharZero (ResidueField A)] (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation)
    (ht : A.valuation w.t≤1) (hs : A.valuation w.s≤1) (hr : A.valuation w.r≤1)
    (hz : 1<A.valuation w.c) (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    coefficient (trial (X^32) (shadow A w w.t 0 w.s w.r) 0) i=0 := by
  let _ : Algebra ℚ A := ringStructure hc
  let φ := rat A.subtype
  let ψ := rat (residue A)
  let p := liftTo A (entry Y w) (h.p11 hc)
  let a := h.overW (liftTo A w.t ht) 0 (liftTo A w.s hs) (liftTo A w.r hr)
  let z := coefficient (trial h.overY a p) i
  have up : φ z=coefficient (trial Y (stub w w.t 0 w.s w.r) (entry Y w)) i := by
    rw [show z=coefficient (trial h.overY a p) i from rfl,section_coefficient φ h.overY_top]
    change coefficient (trial (h.overY.map A.subtype) (mapInput (rat A.subtype) a) (p:K)) i=_
    rw [h.overY_up]
    unfold a
    rw [h.overW_up]
    rfl
  have hz' : A.valuation (φ z)<1 := by rw [up];exact h.slope_all_small hc ht hs hr hz i hi
  have e : ψ z=0 := by
    change residue A z=0
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    exact hz'
  have hp : residue A p=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    exact h.slope_p hc ht hs hr hz
  unfold z at e
  rw [section_coefficient ψ h.overY_top] at e
  change coefficient (trial (h.overY.map (residue A))
    (mapInput (rat (residue A)) a) (residue A p)) i=0 at e
  unfold a at e
  rw [h.overY_down,h.overW_down,hp] at e
  exact e

#print axioms slope_all_small
#print axioms slope_all
end Model
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
