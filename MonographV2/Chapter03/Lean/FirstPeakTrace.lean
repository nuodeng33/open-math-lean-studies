import FirstPeakFinite
import FirstPeakAsymptotic

/-! Transport the affine slope across the two maps from the valuation
ring. This operation never takes the residue of the unbounded constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open IsLocalRing Tail MF25.ReflectionSixthPacket Source
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 30000

def coefficient {R : Type} [CommRing R] (d : Division R) (i : ℕ) :=
  let P := pOf d.Y d.T
  2*(d.s*d.V.coeff (i-2)+d.r*d.V.coeff (i-1))-P.coeff i-2*d.t*d.L.coeff i-
    (2*d.s*d.V.coeff 6-P.coeff 8)*d.V.coeff i

section
variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial R]

theorem coefficient_map (φ : R →+* S) (d : Division R) (hy : Centered d.Y 32)
    (ht : Centered d.T 12) (i : ℕ) :
    φ (coefficient d i)=coefficient (d.transport φ) i := by
  have hp : pOf (d.transport φ).Y (d.transport φ).T=(pOf d.Y d.T).map φ :=
    (actual_p_map φ ht).symm
  simp only [coefficient,Division.v φ ht,Division.l' φ hy ht,hp,coeff_map,map_sub,
    map_mul,map_add,map_ofNat]
  rfl

theorem section_coefficient [Algebra ℚ R] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)
    {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) (p : R) (i : ℕ) :
    φ (coefficient (trial Y w p) i)=coefficient (trial (Y.map φ.toRingHom)
      (mapInput φ w) (φ p)) i := by
  rw [←trial_map φ hy]
  exact coefficient_map φ.toRingHom (trial Y w p) hy (prefix_top Y w p) i
end

namespace Model
variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    {Y : K[X]} {w : RowInput K}

theorem coefficient_small (h : Model v Y w) (hc : CenteredAtZero v)
    (ht : v w.t≤1) (hs : v w.s≤1) (hr : v w.r≤1) (hz : 1<v w.c)
    (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5) :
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
    h.slope_small hc ht hs hr hz i hi
  rw [delta_cut _ _ _ _ _ (by omega) hv hl] at a
  rw [trial,original_prefix h.center]
  exact a

variable {A : ValuationSubring K}

theorem slope_specialization [CharZero (ResidueField A)] (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (ha : A.valuation w.a<1) (hb : A.valuation w.b<1)
    (ht : A.valuation w.t≤1) (hs : A.valuation w.s≤1) (hr : A.valuation w.r≤1)
    (hz : 1<A.valuation w.c) (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5) :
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
  have hz' : A.valuation (φ z)<1 := by rw [up];exact h.coefficient_small hc ht hs hr hz i hi
  have e : ψ z=0 := by
    change residue A z=0
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    exact hz'
  have hp : residue A p=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    exact h.prefix_small hc ha hb
  unfold z at e
  rw [section_coefficient ψ h.overY_top] at e
  change coefficient (trial (h.overY.map (residue A))
    (mapInput (rat (residue A)) a) (residue A p)) i=0 at e
  unfold a at e
  rw [h.overY_down,h.overW_down,hp] at e
  exact e

#print axioms coefficient_map
#print axioms section_coefficient
#print axioms coefficient_small
#print axioms slope_specialization
end Model
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
