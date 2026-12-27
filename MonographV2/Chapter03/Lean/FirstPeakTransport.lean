import FirstPeakLow
import SixthBranchNatural
import FirstPoleRed

/-! Scalar transport for the free prefix and the seven projected
coefficients. These polynomials do not use the size of the second
quotient coordinates. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket
open Source Tail
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 29000

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

def trial (Y : R[X]) (w : RowInput R) (p : R) := input Y (prefixT Y w p) w p

def slopeExpr (Y : R[X]) (w : RowInput R) (p : R) :=
  let B := sectionT Y w
  let G := (lOf Y B).coeff 3-(wOf Y B).coeff 2*w.g-(wOf Y B).coeff 1*w.f
  p^2-(2*hOf Y B*(pOf Y B).coeff 7+2*p*G)

variable [Nontrivial R]

theorem trial_map (φ : R →ₐ[ℚ] S) {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (p : R) :
    (trial Y w p).transport φ.toRingHom=trial (Y.map φ.toRingHom) (mapInput φ w) (φ p) := by
  rw [trial,trial,←prefix_map φ hy]
  rfl

theorem projection_map (φ : R →ₐ[ℚ] S) {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (p : R) (j : ℕ) :
    φ ((trial Y w p).projected j)=
      (trial (Y.map φ.toRingHom) (mapInput φ w) (φ p)).projected j := by
  rw [←trial_map φ hy]
  exact (Division.projection φ.toRingHom (d:=trial Y w p) hy (prefix_top _ _ _) j).symm

theorem slope_map (φ : R →ₐ[ℚ] S) {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (p : R) : φ (slopeExpr Y w p)=slopeExpr (Y.map φ.toRingHom) (mapInput φ w) (φ p) := by
  have ht := section_center Y w
  dsimp only [slopeExpr]
  rw [←sectionT_map φ hy,←l_map φ hy ht,←w_map φ hy ht,←p_map φ ht,←h_map φ hy ht]
  simp only [mapInput,coeff_map,map_sub,map_add,map_mul,map_pow,map_ofNat]
  rfl

omit [Nontrivial R] in
theorem prefix_zero (Y : R[X]) (w : RowInput R) (hx : w.x=0) :
    prefixT Y w 0=sectionT Y w := by
  rw [←recovers_section,hx,zero_mul]

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K}

def entry (Y : K[X]) (w : RowInput K) := (pOf Y (sectionT Y w)).coeff 11

def stub (w : RowInput K) (t c s r : K) : RowInput K :=
  ⟨w.a,w.b,w.d,w.f,w.g,0,t,0,c,s,r⟩

theorem original_prefix (hy : Centered Y 32) (w : RowInput K) (t c s r : K) :
    prefixT Y (stub w t c s r) (entry Y w)=sectionT Y w := by
  rw [entry,(sectionT_ok hy w).P11,section_h hy]
  exact recovers_section Y w

namespace Model
variable (h : Model v Y w)
include h

theorem actual_slope (t c s r : K) :
    slopeExpr Y (stub w t c s r) (entry Y w)=0 := by
  have p := Cubic.monic h.center w (congrFun h.solve 0)
  rw [entry,h.change_eq,slopeExpr]
  exact sub_eq_zero.mpr p

theorem actual_projection (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    (trial Y (stub w w.t w.c w.s w.r) (entry Y w)).projected i=0 := by
  rw [trial,original_prefix h.center]
  exact h.projected i hi
end Model

#print axioms trial_map
#print axioms projection_map
#print axioms slope_map
#print axioms original_prefix
#print axioms Model.actual_slope
#print axioms Model.actual_projection
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
