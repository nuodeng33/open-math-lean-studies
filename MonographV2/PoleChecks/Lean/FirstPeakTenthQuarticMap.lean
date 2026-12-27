import FirstPeakTenthQuarticFrame
import FirstPeakTenthFiniteTest

/-! Transport of the scaled quartic equations, including the entries whose weights differ from that of the constant. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
namespace Rescaled
set_option maxHeartbeats 7800000
set_option maxRecDepth 62000
variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial R]
    (f : R →+* S) (d : Division R) (hy : Centered d.Y 32) (ht : Centered d.T 12)
include hy ht

theorem level_map (z : R) (i : ℕ) : level (d.transport f) (f z) i=f (level d z i) := by
  have p : pOf (d.transport f).Y (d.transport f).T=(pOf d.Y d.T).map f :=
    (actual_p_map f ht).symm
  have v : (d.transport f).Y%ₘ(d.transport f).T=(d.Y%ₘd.T).map f :=
    (map_modByMonic _ ht.monic).symm
  have m (T V W L P O : R[X]) (s r : R) :
      Wide.lower (T.map f) (V.map f) (W.map f) (L.map f) (P.map f) (O.map f)
        (f z) 1 (f s) (f r)=(Wide.lower T V W L P O z 1 s r).map f := by
    simp [Wide.lower,Wide.quad,Wide.lin,Wide.E,Wide.Q,Wide.J,Wide.B,coeff_map,map_ofNat]
  have t : (d.transport f).T=d.T.map f := rfl
  have s : (d.transport f).s=f d.s := rfl
  have r : (d.transport f).r=f d.r := rfl
  dsimp only [level]
  rw [p,v,Division.v f ht,Division.w f hy ht,Division.l' f hy ht,t,s,r,m,coeff_map,coeff_map,
    coeff_map,map_sub,map_mul]

theorem low_map (z a b c : R) (i : ℕ) :
    low (d.transport f) (f z) (f a) (f b) (f c) i=f (low d z a b c i) := by
  have p : pOf (d.transport f).Y (d.transport f).T=(pOf d.Y d.T).map f :=
    (actual_p_map f ht).symm
  have s : (d.transport f).s=f d.s := rfl
  have r : (d.transport f).r=f d.r := rfl
  have e : (d.transport f).P=f d.P := rfl
  simp only [low,p,s,r,e,Division.v f ht,Division.l' f hy ht,coeff_map,level_map f d hy ht,
    map_mul,map_sub,map_add,map_ofNat,apply_ite f,map_zero]

theorem natural (z a b : R) (i : Fin 8) :
    assemble (d.transport f) (f z) (f a) (f b) i=f (assemble d z a b i) := by
  have p : (d.transport f).P=f d.P := rfl
  have s : (d.transport f).s=f d.s := rfl
  have r : (d.transport f).r=f d.r := rfl
  have n : (d.transport f).N=f d.N := by
    rw [Division.N,Division.N,p,Division.v f ht,coeff_map,map_sub,map_mul]
    rw [show pOf (d.transport f).Y (d.transport f).T=(pOf d.Y d.T).map f from
      (actual_p_map f ht).symm,coeff_map]
  fin_cases i <;>
    simp [assemble,nine,seven,p,s,r,n,Division.k,Division.l,Division.A,Division.B,
      Division.v f ht,Division.w f hy ht,level_map f d hy ht,←low_map f d hy ht,map_ofNat]

omit hy ht in
theorem equations_map [Algebra ℚ R] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (Y : R[X])
    (h : Centered Y 32) (w : RowInput R) (p z a b : R) :
    φ ∘ equations Y w p z a b=equations (Y.map φ.toRingHom) (mapInput φ w)
      (φ p) (φ z) (φ a) (φ b) := by
  funext i
  rw [Function.comp_apply,equations,equations,←trial_map φ h]
  exact (natural φ.toRingHom _ h (prefix_top _ _ _) z a b i).symm

#print axioms level_map
#print axioms low_map
#print axioms natural
#print axioms equations_map
end Rescaled
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
