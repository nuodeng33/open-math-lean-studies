import FirstPeakPoleLayerMap
import FirstPeakTenthFiniteTest

/-! The high projection and three compensated rows at a pole. Two independent multipliers keep the argument valid before either transformed constant is known to be integral. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source
namespace Vertical
variable {R S : Type} [CommRing R] [CommRing S]

def part (d : Division R) (z : R) (i : ℕ) :=
  z*d.projected i+coefficient d i+(if i=3 then d.t*d.P else 0)

def finish (d : Division R) (w : RowInput R) (a b e : R) (i : ℕ) :=
  a*(PolarLayer.offset d i-d.projected 11*(if i=3 then d.t else 0))+
    b*PolarLayer.drift d w i+e*(d.L.coeff i-(if i=3 then d.P else 0))

def assemble (d : Division R) (w : RowInput R) (z a b l k e : R) : Fin 9 → R :=
  ![z*d.seventh+d.N,part d z 6,part d z 5,part d z 3,
    a*d.projected 11-b*d.H,a*d.seventh+b*d.J,
    finish d w l k e 6,finish d w l k e 5,finish d w l k e 3]

def equations [Algebra ℚ R] (Y : R[X]) (w : RowInput R) (p z a b l k e : R) :=
  assemble (trial Y {w with c:=0} p) w z a b l k e

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K}
    {z a b l k e : K}

theorem actual (h : Model v Y w) (nz : z*w.c=1)
    (m : b=a*(w.c*w.x)) (n : k=l*(w.c*w.x)) (t : e=l*(w.c*(w.u-2*w.t))) :
    equations Y w (entry Y w) z a b l k e=0 := by
  let d := PolarLayer.point Y w
  have r : trial Y {w with c:=0} (entry Y w)=d := by
    have p : prefixT Y {w with c:=0} (entry Y w)=sectionT Y w :=
      original_prefix h.center w 0 0 0 0
    rw [trial,p]
    rfl
  have h11 : d.projected 11=w.c*d.P := (Tie.upper h).1
  have h7 : d.seventh= -(w.c*w.x)*d.J := (Tie.upper h).2.2.2
  have key : d.P=w.x*d.H := (sectionT_ok h.center w).P11
  have hj : w.x*d.J-d.N=0 := (Constant.seventh_identity h.center w).symm.trans
    (congrFun h.solve 0)
  have middle (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) : part d z i=0 := by
    have h0 : 0=d.projected i+w.c*(coefficient d i+(if i=3 then d.t*d.P else 0)) :=
      Tie.affine h i (by omega)
    rw [part]
    linear_combination -z*h0-(coefficient d i+(if i=3 then d.t*d.P else 0))*nz
  have last (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) : finish d w l k e i=0 := by
    have q : 0=PolarLayer.offset d i+w.c*w.x*PolarLayer.drift d w i+
      w.c*(w.u-2*w.t)*d.L.coeff i+d.projected 11*(if i=3 then d.t-w.u else 0) :=
      PolarLayer.equation h i hi
    rw [finish,n,t]
    by_cases h3 : i=3
    · rw [ite_eq_left h3,ite_eq_left h3,h11] 
      rw [ite_eq_left h3,h11] at q
      have et : d.t=w.t := rfl
      rw [et] at q ⊢
      linear_combination -l*q
    rw [ite_eq_right h3,ite_eq_right h3]
    rw [ite_eq_right h3] at q
    linear_combination -l*q
  rw [equations,r]
  funext i
  fin_cases i
  · change z*d.seventh+d.N=0
    rw [h7]
    linear_combination -w.x*d.J*nz-hj
  · exact middle 6 (by decide)
  · exact middle 5 (by decide)
  · exact middle 3 (by decide)
  · change a*d.projected 11-b*d.H=0
    rw [h11,key,m];ring
  · change a*d.seventh+b*d.J=0
    rw [h7,m];ring
  · exact last 6 (by decide)
  · exact last 5 (by decide)
  exact last 3 (by decide)

variable [Algebra ℚ R] [Algebra ℚ S] [Nontrivial R]

theorem natural (φ : R →ₐ[ℚ] S) (d : Division R)
    (hy : Centered d.Y 32) (ht : Centered d.T 12) (w : RowInput R)
    (z a b l k e : R) (i : Fin 9) :
    assemble (d.transport φ.toRingHom) (mapInput φ w) (φ z) (φ a) (φ b) (φ l) (φ k) (φ e) i=
      φ (assemble d w z a b l k e i) := by
  let f := φ.toRingHom
  have g : (d.transport f).G=f d.G := rfl
  have a0 : (d.transport f).F=f d.F := rfl
  have p : (d.transport f).P=f d.P := rfl
  have t : (d.transport f).t=f d.t := rfl
  have h : (d.transport f).H=f d.H := (actual_h_map f hy ht).symm
  have n : (d.transport f).N=f d.N := by
    rw [Division.N,Division.N,p,Division.v f ht,coeff_map,map_sub,map_mul]
    rw [show pOf (d.transport f).Y (d.transport f).T=(pOf d.Y d.T).map f from
      (actual_p_map f ht).symm,coeff_map]
  have u (j : ℕ) : PolarLayer.drift (d.transport f) (mapInput φ w) j=f (PolarLayer.drift d w j) :=
    PolarLayer.drift_map φ d hy ht w j
  change assemble (d.transport f) (mapInput φ w) (f z) (f a) (f b) (f l) (f k) (f e) i=
    f (assemble d w z a b l k e i)
  fin_cases i <;>
    simp [assemble,part,finish,PolarLayer.offset,g,a0,p,t,h,n,u,Division.J,Division.k,Division.l,
      Division.A,Division.B,Division.ninth,Division.seventh,Division.v f ht,Division.w f hy ht,
      Division.l' f hy ht,Division.projection f hy ht,←coefficient_map f d hy ht,coeff_map]

theorem equations_map (φ : R →ₐ[ℚ] S) (Y : R[X]) (hy : Centered Y 32)
    (w : RowInput R) (p z a b l k e : R) :
    φ ∘ equations Y w p z a b l k e=
      equations (Y.map φ.toRingHom) (mapInput φ w) (φ p) (φ z) (φ a) (φ b) (φ l) (φ k) (φ e) := by
  have h : mapInput φ {w with c:=0}={mapInput φ w with c:=0} := by simp [mapInput]
  funext i
  rw [Function.comp_apply,equations,equations,←h,←trial_map φ hy]
  exact (natural φ _ hy (prefix_top _ _ _) w z a b l k e i).symm

#print axioms actual
#print axioms natural
#print axioms equations_map
end Vertical
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
