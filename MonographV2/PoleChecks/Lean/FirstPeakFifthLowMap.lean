import FirstPeakFifthLowObserve
import FirstPeakLayerPull
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The observation vector commutes with ring homomorphisms, including reduction modulo an arbitrary seventh power. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Tail
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 64000
open FiniteLayer
variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial R]
    (φ : R →+* S) (D : Division R) (hy : Centered D.Y 32) (ht : Centered D.T 12)
include hy ht

theorem upper_map (z : R) :
    u10 (D.transport φ) (φ z)=φ (u10 D z) ∧ u7 (D.transport φ) (φ z)=φ (u7 D z) := by
  have pi : pOf (D.transport φ).Y (D.transport φ).T=(pOf D.Y D.T).map φ :=
    (actual_p_map φ ht).symm
  have vi : (D.transport φ).Y%ₘ(D.transport φ).T=(D.Y%ₘD.T).map φ :=
    (map_modByMonic _ ht.monic).symm
  have s0 : (D.transport φ).s=φ D.s := rfl
  have r0 : (D.transport φ).r=φ D.r := rfl
  have p0 : (D.transport φ).P=φ D.P := rfl
  have t0 : (D.transport φ).T=D.T.map φ := rfl
  have lin0 : Wide.lin (D.T.map φ) (D.V.map φ) (D.W.map φ) ((pOf D.Y D.T).map φ)
      1 (φ D.s) (φ D.r)=(Wide.lin D.T D.V D.W (pOf D.Y D.T) 1 D.s D.r).map φ := by
    simp [Wide.lin,Wide.E,Wide.J,Wide.B,coeff_map]
  simp only [u7,u10,u9,u11,pi,vi]
  simp only [s0,r0,p0,Division.v φ ht,Division.w φ hy ht,t0,
    lin0,coeff_map,map_add,map_sub,map_mul,and_self]

theorem natural (z q : R) (i : Fin 15) :
    observations (D.transport φ) (φ z) (φ q) i=φ (observations D z q i) := by
  have hv : Centered D.V 8 := v_top hy ht
  have u : wbar (D.V.map φ) (D.W.map φ)=(wbar D.V D.W).map φ := by simp [wbar,coeff_map]
  have a0 : (D.transport φ).Y/ₘ(D.transport φ).T=(D.Y/ₘD.T).map φ :=
    (map_divByMonic _ ht.monic).symm
  have b0 : (D.transport φ).Y%ₘ(D.transport φ).T=(D.Y%ₘD.T).map φ :=
    (map_modByMonic _ ht.monic).symm
  have f0 : (D.transport φ).F=φ D.F := rfl
  obtain ⟨a,b,c,_⟩ := Division.shift_map φ hv (D.Y/ₘD.T) (wbar D.V D.W)
  obtain ⟨top,rem⟩ := upper_map φ D hy ht z
  have lo := Thin.UnitPhase.signal_map φ D hy ht z q
  fin_cases i
  · exact top
  · exact (congrArg (fun H : S[X] => H.coeff 11) b0).trans (coeff_map φ 11)
  · exact lo 2
  · exact Thin.UnitPhase.beta_map φ D hy ht z q 6
  · exact rem
  · exact lo 3
  · exact lo 0
  all_goals
    simp [observations,sixAt,threeAt,first,middle,last,Division.k,Division.l,
      a0,f0,Division.v φ ht,Division.w φ hy ht,u,a,b,c,coeff_map]
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth.Calc

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth.Calc
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Tail FiniteLayer
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 64000
variable {A : Type} [CommRing A] [Algebra ℚ A] [IsDomain A]
def levelOf (i : Fin 15) := bound.getD i.val 0
theorem degree_lt (i : Fin 15) : levelOf i<7 := by fin_cases i <;> decide
omit [IsDomain A] in
theorem exact_rhs (v : ℕ → A) (i : Fin 15) :
    (rhs i.val).read v=v 0^levelOf i*((initial.getD i.val nul).read v+
      v 0*(Expr.lit (tails.getD i.val [])).read v) := by
  have p := degree_lt i
  have k (n : ℕ) (hn : n<64) : (clock n).read v=v 0^n := read_z v n hn
  rw [rhs,Expr.read_add,Expr.read_mul,Expr.read_mul,k _ (by unfold levelOf at p;omega),
    k _ (by unfold levelOf at p;omega)]
  unfold levelOf
  ring

def Models (v : ℕ → A) (D : Division A) (z0 q0 : A) :=
  ∀ {S : Type} [CommRing S] [Algebra ℚ S] [Nontrivial S] (φ : A →ₐ[ℚ] S),
    φ (v 0)^(6+1)=0 →
      D.transport φ.toRingHom=point (φ ∘ v) ∧ φ z0=z.read (φ ∘ v) ∧ φ q0=q.read (φ ∘ v)

theorem precision (v : ℕ → A) (D : Division A) (hy : Centered D.Y 32) (ht : Centered D.T 12)
    (z0 q0 : A) (hn : ¬IsUnit (v 0)) (h : Models v D z0 q0) (i : Fin 15) :
    ∃ e : A, observations D z0 q0 i=v 0^levelOf i*((initial.getD i.val nul).read v+v 0*e) := by
  let I : Ideal A := Ideal.span {v 0^7}
  let φ : A →ₐ[ℚ] A ⧸ I := Ideal.Quotient.mkₐ ℚ I
  have iff0 (a : A) : φ a=0 ↔ v 0^7 ∣ a := Ideal.Quotient.eq_zero_iff_dvd _ _
  have nil : φ (v 0)^(6+1)=0 := by rw [←map_pow];exact (iff0 _).mpr dvd_rfl
  have nz : φ 1≠0 := by
    intro w
    have k : v 0 ∣ 1 := dvd_trans (dvd_pow_self _ (by decide : (7:ℕ)≠0)) ((iff0 1).mp w)
    exact hn (isUnit_iff_dvd_one.mpr k)
  let _ : Nontrivial (A ⧸ I) := ⟨⟨φ 1,0,nz⟩⟩
  obtain ⟨a,b,c⟩ := h φ nil
  have eq : φ (observations D z0 q0 i-(rhs i.val).read v)=0 := by
    rw [map_sub,expr_map]
    have p := natural φ.toRingHom D hy ht z0 q0 i
    change observations (D.transport φ.toRingHom) (φ z0) (φ q0) i=φ (observations D z0 q0 i) at p
    rw [←p,a,b,c,factored _ nil,sub_self]
  obtain ⟨e,he⟩ := (iff0 _).mp eq
  rw [exact_rhs] at he
  have deg : 7=levelOf i+1+(6-levelOf i) := by have u := degree_lt i;omega
  rw [deg,pow_add,pow_add,pow_one] at he
  refine ⟨(Expr.lit (tails.getD i.val [])).read v+v 0^(6-levelOf i)*e,?_⟩
  linear_combination he

#print axioms upper_map
#print axioms natural
#print axioms exact_rhs
#print axioms precision
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Fifth.Calc
