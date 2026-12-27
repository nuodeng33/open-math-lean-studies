import FirstPeakPoleLayerFrame
import BRowNaturalFull

/-! The sixteen corrected coefficients commute with specialization, including the terms carrying c times x. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    [Nontrivial A] (φ : A →ₐ[ℚ] B)
    (d : Division A) (hy : Centered d.Y 32) (ht : Centered d.T 12)
include hy ht

theorem drift_map (w : RowInput A) (i : ℕ) :
    drift (d.transport φ.toRingHom) (mapInput φ w) i=φ (drift d w i) := by
  let f := φ.toRingHom
  let U := wbar d.V d.W
  have u : wbar (d.V.map f) (d.W.map f)=U.map f := by simp [U,wbar,coeff_map]
  have q : (d.transport f).Y/ₘ(d.transport f).T=(d.Y/ₘd.T).map f := (map_divByMonic _ ht.monic).symm
  have hv : Centered d.V 8 := v_top hy ht
  have h : (d.transport f).H=f d.H := (actual_h_map f hy ht).symm
  obtain ⟨_,a,b,c⟩ := Division.shift_map f hv (d.Y/ₘd.T) U
  change drift (d.transport f) _ i=f (drift d w i)
  simp only [drift]
  rw [Division.v f ht,Division.w f hy ht,h,u,q,a,b,c]
  have s : (d.transport f).s=f d.s := rfl
  have r : (d.transport f).r=f d.r := rfl
  simp only [s,r,coeff_map,map_sub,map_add,map_mul,apply_ite f]
  rfl

theorem assemble_map (w : RowInput A) (s : A[X]) (i : Fin 16) :
    assemble (d.transport φ.toRingHom) (mapInput φ w) (s.map φ.toRingHom) i=
      φ (assemble d w s i) := by
  let f := φ.toRingHom
  have g : (d.transport f).G=f d.G := rfl
  have a : (d.transport f).F=f d.F := rfl
  have p : (d.transport f).P=f d.P := rfl
  have t : (d.transport f).t=f d.t := rfl
  have h : (d.transport f).H=f d.H := (actual_h_map f hy ht).symm
  have w0 (j : ℕ) : drift (d.transport f) (mapInput φ w) j=f (drift d w j) :=
    drift_map φ d hy ht w j
  change assemble (d.transport f) (mapInput φ w) (s.map f) i=f (assemble d w s i)
  fin_cases i <;>
    simp [assemble,pair,tri,offset,g,a,p,t,h,w0,Division.J,Division.k,Division.l,Division.A,Division.B,
      Division.ninth,Division.seventh,Division.v f ht,Division.w f hy ht,Division.l' f hy ht,
      Division.projection f hy ht,←coefficient_map f d hy ht,coeff_map]

omit hy ht in
theorem frame_map {Y : A[X]} (h : Centered Y 32) (w : RowInput A) (i : Fin 16) :
    frame (Y.map φ.toRingHom) (mapInput φ w) i=φ (frame Y w i) := by
  have p : point (Y.map φ.toRingHom) (mapInput φ w)=(point Y w).transport φ.toRingHom := by
    rw [point,←sectionT_map φ h,←p_map φ (section_center Y w),coeff_map]
    simp only [point,Division.transport,input,map_zero]
    rfl
  have q : mapInput φ {w with c:=0}={mapInput φ w with c:=0} := by simp [mapInput]
  rw [frame,p,←q,←secS_map φ h]
  exact assemble_map φ (point Y w) h (section_center Y w) w _ i

#print axioms drift_map
#print axioms assemble_map
#print axioms frame_map
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
