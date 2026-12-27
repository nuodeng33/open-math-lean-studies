import FirstPeakThinSystem
import FirstPeakTenthQuarticMap

/-! Naturality for the full signed projection with the denominator-free ninth relation and the extra reciprocal quotient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source Tenth.Rescaled
namespace Thin
set_option maxHeartbeats 12000000
set_option maxRecDepth 62000
variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial R]
    (f : R →+* S) (d : Division R) (hy : Centered d.Y 32) (ht : Centered d.T 12)

include hy ht

theorem turn_map (e : R) (i : ℕ) :
    flip (d.transport f) (f e) i=f (flip d e i) := by
  have hv : Centered d.V 8 := v_top hy ht
  have u : wbar (d.V.map f) (d.W.map f)=(wbar d.V d.W).map f := by
    simp [wbar,coeff_map]
  have v : (d.transport f).Y/ₘ(d.transport f).T=(d.Y/ₘd.T).map f :=
    (map_divByMonic _ ht.monic).symm
  obtain ⟨a,b,c,z⟩ := Division.shift_map f hv (d.Y/ₘd.T) (wbar d.V d.W)
  dsimp only [flip]
  rw [v,Division.v f ht,Division.w f hy ht,u,a,b,c,z]
  simp [coeff_map]

theorem clear_map (z q c : R) (i : ℕ) :
    clear (d.transport f) (f z) (f q) (f c) i=f (clear d z q c i) := by
  have p : pOf (d.transport f).Y (d.transport f).T=(pOf d.Y d.T).map f :=
    (actual_p_map f ht).symm
  have x : (d.transport f).P=f d.P := rfl
  simp only [clear,nine,Division.A,Division.v f ht,Division.l' f hy ht,x,p,
    level_map f d hy ht,coeff_map,map_sub,map_add,map_mul,map_ofNat,apply_ite f,map_zero]

omit hy ht in
theorem system_map [Algebra ℚ R] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)
    (d : Division R) (h : Centered d.Y 32) (k : Centered d.T 12)
    (z q u e : R) (i : Fin 11) :
    system (d.transport φ.toRingHom) (φ z) (φ q) (φ u) (φ e) i=φ (system d z q u e i) := by
  let r := φ.toRingHom
  have p : pOf (d.transport r).Y (d.transport r).T=(pOf d.Y d.T).map r :=
    (actual_p_map r k).symm
  have a : (d.transport r).H=r d.H := (actual_h_map r h k).symm
  have b : (d.transport r).F=r d.F := rfl
  have j : (d.transport r).G=r d.G := rfl
  have n : (d.transport r).P=r d.P := rfl
  have s : (d.transport r).s=r d.s := rfl
  have t : (d.transport r).r=r d.r := rfl
  have u0 (m : ℚ) : r (algebraMap ℚ R m)=algebraMap ℚ S m := φ.commutes m
  change system (d.transport r) (r z) (r q) (r u) (r e) i=r (system d z q u e i)
  fin_cases i <;>
    simp [system,a,b,j,n,s,t,p,u0,Division.N,Division.J,nine,seven,Division.A,Division.B,
      Division.k,Division.l,Division.v r k,Division.w r h k,Division.l' r h k,level_map r d h k,
      three,six,five,←clear_map r d h k,extra,turn_map r d h k,coeff_map,map_ofNat]

#print axioms turn_map
#print axioms clear_map
#print axioms system_map
end Thin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
