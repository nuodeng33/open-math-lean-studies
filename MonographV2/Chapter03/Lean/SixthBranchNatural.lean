import SixthBranchPrefix
import SixthOriginalSourceNatural

/-! Naturality of the complete eleven-row polynomial, from the original
ordered section with the independent prefix, under rational algebra maps. -/
namespace MF25.ReflectionSixthPacket.Source
open Polynomial MultiplicationBudget MultiplicationBudget.OrderedB MultiplicationBudget.BRowBridge
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000
variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial R]

section
variable [Algebra ℚ R] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)

theorem prefix_map {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) (P : R) :
    (prefixT Y w P).map φ.toRingHom=prefixT (Y.map φ.toRingHom) (mapInput φ w) (φ P) := by
  have h₁ := fixP_center (Y:=Y) (T3_center Y w) (by decide : 3<4) P
  have h₂ := fixP_center (Y:=Y) h₁ (by decide : 2<4) 0
  have h : φ ((vOf Y (T3 Y w)).coeff 6)=(vOf Y (T3 Y w) |>.map φ.toRingHom).coeff 6 := by
    rw [coeff_map]
    rfl
  dsimp only [prefixT]
  rw [fixP_map φ h₂,fixP_map φ h₁,fixP_map φ (T3_center Y w),map_mul,map_zero,
    h,v_map φ (T3_center Y w),T3_map φ hy]

end

namespace Division
variable (φ : R →+* S)

def transport (d : Division R) : Division S :=
  ⟨d.Y.map φ,d.T.map φ,φ d.F,φ d.G,φ d.t,φ d.c,φ d.s,φ d.r,φ d.P⟩

variable {d : Division R} (hy : Centered d.Y 32) (ht : Centered d.T 12)
include ht
omit [Nontrivial R] in
theorem v : (d.transport φ).V=d.V.map φ := (actual_v_map φ ht).symm
include hy
theorem w : (d.transport φ).W=d.W.map φ := (actual_w_map φ hy ht).symm
theorem l' : (d.transport φ).L=d.L.map φ := (actual_l_map φ hy ht).symm
theorem denominator : (d.transport φ).D=d.D.map φ := by
  rw [D,w φ hy ht]
  exact (actual_dFactor_scalar_map φ d.T d.W d.t d.c d.s d.r).symm
theorem quotient : (d.transport φ).Q=d.Q.map φ ∧ (d.transport φ).Remainder=d.Remainder.map φ := by
  have h : Centered d.D 12 := dFactor_center ht (w_top hy ht) _ _ _ _
  rw [Q,Remainder,denominator φ hy ht,Q,Remainder,map_divByMonic _ h.monic,map_modByMonic _ h.monic]
  exact ⟨rfl,rfl⟩

omit hy ht [Nontrivial R] in
theorem shift_map {V : R[X]} (hv : Centered V 8) (Q U : R[X]) :
    shiftR0 (Q.map φ) (V.map φ)=(shiftR0 Q V).map φ ∧
    shiftR1 (Q.map φ) (V.map φ) (U.map φ)=(shiftR1 Q V U).map φ ∧
    shiftR2 (Q.map φ) (V.map φ) (U.map φ)=(shiftR2 Q V U).map φ ∧
    shiftR3 (Q.map φ) (V.map φ) (U.map φ)=(shiftR3 Q V U).map φ := by
  simp only [shiftR0,shiftR1,shiftR2,shiftR3,shiftH0,shiftH1,shiftH2,
    map_divByMonic _ hv.monic,map_modByMonic _ hv.monic,Polynomial.map_mul]
  repeat' constructor

theorem reversed (e : R) (j : ℕ) : (d.transport φ).rev (φ e) j=φ (d.rev e j) := by
  have hv : Centered d.V 8 := v_top hy ht
  have u : wbar (d.V.map φ) (d.W.map φ)=(wbar d.V d.W).map φ := by
    simp [wbar,coeff_map]
  obtain ⟨a,b,c,z⟩ := shift_map φ hv d.Q (wbar d.V d.W)
  dsimp only [rev]
  rw [(quotient φ hy ht).1,v φ ht,w φ hy ht,u,a,b,c,z]
  simp [coeff_map]

theorem projection (j : ℕ) : (d.transport φ).projected j=φ (d.projected j) := by
  rw [projected,(quotient φ hy ht).2,v φ ht,projected]
  simp [coeff_map]

theorem vector_map (e : R) (i : Fin 11) :
    (d.transport φ).vector (φ e) i=φ (d.vector e i) := by
  have hp : pOf (d.transport φ).Y (d.transport φ).T=(pOf d.Y d.T).map φ :=
    (actual_p_map φ ht).symm
  have hh : (d.transport φ).H=φ d.H := (actual_h_map φ hy ht).symm
  have f : (d.transport φ).F=φ d.F := rfl
  have g : (d.transport φ).G=φ d.G := rfl
  have p : (d.transport φ).P=φ d.P := rfl
  fin_cases i <;>
    simp [vector,J,N,A,B,k,l,ninth,seventh,hh,hp,f,g,p,l' φ hy ht,w φ hy ht,v φ ht,
      projection φ hy ht,reversed φ hy ht,coeff_map]

end Division

variable [Algebra ℚ R] [Algebra ℚ S]
theorem equations_map (φ : R →ₐ[ℚ] S) {Y : R[X]} (hy : Centered Y 32)
    (w : RowInput R) (e P : R) (i : Fin 11) :
    equations (Y.map φ.toRingHom) (mapInput φ w) (φ e) (φ P) i=φ (equations Y w e P i) := by
  let d := input Y (prefixT Y w P) w P
  rw [equations,←prefix_map φ hy]
  exact Division.vector_map φ.toRingHom (d:=d) hy (prefix_top Y w P) e i

#print axioms prefix_map
#print axioms Division.reversed
#print axioms Division.vector_map
#print axioms equations_map
end
end MF25.ReflectionSixthPacket.Source
