import FirstPeakWide
import FirstPeakScalar

/-! Scalar extension of the rescaled rows. Only the neutral division is used. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {R S : Type} [CommRing R] [CommRing S]

def bottom (d : Division R) (z t s r : R) :=
  lower d.T d.V d.W d.L (pOf d.Y d.T) (d.Y%ₘd.T) z t s r

def column (d : Division R) (z t s r : R) :=
  slope d.V d.L (pOf d.Y d.T) z t s r

theorem lower_map (φ : R →+* S) (T V W L P O : R[X]) (z t s r : R) :
    (lower T V W L P O z t s r).map φ=lower (T.map φ) (V.map φ) (W.map φ)
      (L.map φ) (P.map φ) (O.map φ) (φ z) (φ t) (φ s) (φ r) := by
  simp only [lower,quad,lin,Q,J,E,B,coeff_map,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_sub,Polynomial.map_neg,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat,
    _root_.map_mul,_root_.map_sub,_root_.map_pow,map_neg,_root_.map_ofNat]

theorem slope_map (φ : R →+* S) (V L P : R[X]) (z t s r : R) :
    (slope V L P z t s r).map φ=slope (V.map φ) (L.map φ) (P.map φ)
      (φ z) (φ t) (φ s) (φ r) := by
  simp only [slope,B,coeff_map,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat,
    _root_.map_mul,_root_.map_ofNat]

theorem bottom_map [Nontrivial R] (φ : R →+* S) {d : Division R} (hy : Centered d.Y 32)
    (ht : Centered d.T 12) (z t s r : R) :
    (bottom d z t s r).map φ=bottom (d.transport φ) (φ z) (φ t) (φ s) (φ r) := by
  have hp : pOf (d.transport φ).Y (d.transport φ).T=(pOf d.Y d.T).map φ :=
    (actual_p_map φ ht).symm
  have hT : (d.transport φ).T=d.T.map φ := rfl
  have hO : (d.transport φ).Y%ₘ(d.transport φ).T=(d.Y%ₘd.T).map φ :=
    (map_modByMonic _ ht.monic).symm
  rw [bottom,bottom,Division.v φ ht,Division.w φ hy ht,Division.l' φ hy ht,hp,hO,hT]
  exact lower_map .. 

theorem column_map [Nontrivial R] (φ : R →+* S) {d : Division R} (hy : Centered d.Y 32)
    (ht : Centered d.T 12) (z t s r : R) :
    (column d z t s r).map φ=column (d.transport φ) (φ z) (φ t) (φ s) (φ r) := by
  have hp : pOf (d.transport φ).Y (d.transport φ).T=(pOf d.Y d.T).map φ :=
    (actual_p_map φ ht).symm
  rw [column,column,Division.v φ ht,Division.l' φ hy ht,hp]
  exact slope_map ..

theorem cube_map (φ : R →+* S) (W : R[X]) (t s r : R) :
    (cube W t s r).map φ=cube (W.map φ) (φ t) (φ s) (φ r) := by
  simp only [cube,E,B,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat,_root_.map_mul,_root_.map_pow,_root_.map_ofNat]

variable {K : Type} [Field K] {A : ValuationSubring K}

theorem lift_cut (M N : A[X]) (i : ℕ) :
    reads A (cut (M.map A.subtype) i (N.map A.subtype))
      (cut (M.map (residue A)) i (N.map (residue A))) :=
  (read_polynomial N i).sub ((read_polynomial N 8).mul (read_polynomial M i))

theorem lift_rows (d : Division A) (hy : Centered d.Y 32) (ht : Centered d.T 12)
    (z t s r : A) (i : ℕ) :
    let a := d.transport A.subtype
    let b := d.transport (residue A)
    let f := residue A
    reads A (cut a.V i (bottom a z t s r)) (cut b.V i (bottom b (f z) (f t) (f s) (f r))) ∧
    reads A (cut a.V i (column a z t s r)) (cut b.V i (column b (f z) (f t) (f s) (f r))) ∧
    reads A (cut a.V i (cube a.W t s r)) (cut b.V i (cube b.W (f t) (f s) (f r))) := by
  have x := lift_cut d.V (bottom d z t s r) i
  have y := lift_cut d.V (column d z t s r) i
  rw [←Division.v A.subtype ht,←Division.v (residue A) ht,bottom_map A.subtype hy ht,bottom_map (residue A) hy ht] at x
  rw [←Division.v A.subtype ht,←Division.v (residue A) ht,column_map A.subtype hy ht,column_map (residue A) hy ht] at y
  have w := lift_cut d.V (cube d.W t s r) i
  rw [←Division.v A.subtype ht,←Division.v (residue A) ht,cube_map,cube_map,←Division.w A.subtype hy ht,←Division.w (residue A) hy ht] at w
  exact ⟨x,y,w⟩

#print axioms bottom_map
#print axioms column_map
#print axioms cube_map
#print axioms lift_rows
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

