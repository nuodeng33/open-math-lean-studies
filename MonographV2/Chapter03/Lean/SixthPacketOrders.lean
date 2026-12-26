import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Formal change of parameter for the punctured sixth packet. -/
namespace MF25.ReflectionSixthPacket
open PowerSeries
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 22000
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

/-- The algebraic closure is used only for the root of the constant term.
All higher coefficients come from formal inversion of a simple series. -/
theorem unit_root_series {n : ℕ} (hn : 0 < n) (u : K⟦X⟧)
    (hu : constantCoeff u ≠ 0) :
    ∃ R : K⟦X⟧, R^n=u ∧ constantCoeff R ≠ 0 := by
  let a := constantCoeff u
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  have hz0 : z ≠ 0 := by
    intro h
    rw [h,zero_pow hn.ne'] at hz
    exact hu hz.symm
  let P : K⟦X⟧ := (C z + X)^n - C a
  have hc : constantCoeff P = 0 := by simp [P,hz]
  have h1 : IsUnit (P.coeff 1) := by
    have hh : P.coeff 1=(n:K)*z^(n-1) := by
      rw [show P=(C z+X)^n-C a by rfl,map_sub,coeff_one_pow]
      simp
    rw [hh]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hz0))
  let Q := P.substInvOfIsUnit h1
  have hq0 : constantCoeff Q = 0 := by simp [Q]
  have hq : HasSubst Q := HasSubst.of_constantCoeff_zero' hq0
  have h : P.subst Q = X := P.subst_substInvOfIsUnit_right hc h1
  have he : (C z + Q)^n - C a = X := by
    unfold P at h
    rw [subst_sub hq,subst_pow hq,subst_add hq,subst_X hq,subst_C,subst_C] at h
    exact h
  let A := u - C a
  have hA0 : constantCoeff A = 0 := by simp [A,a]
  have hA : HasSubst A := HasSubst.of_constantCoeff_zero' hA0
  refine ⟨C z+Q.subst A,?_,?_⟩
  · have hv := congrArg (fun p : K⟦X⟧ => p.subst A) he
    change ((C z+Q)^n-C a).subst A = (X:K⟦X⟧).subst A at hv
    rw [subst_sub hA,subst_pow hA,subst_add hA,subst_C,subst_C,subst_X hA] at hv
    change (C z+Q.subst A)^n-C a=u-C a at hv
    exact (sub_add_cancel _ (C a)).symm.trans
      ((congrArg (fun p : K⟦X⟧ => p + C a) hv).trans (sub_add_cancel _ _))
  · have hzero : constantCoeff (Q.subst A) = 0 :=
      constantCoeff_subst_eq_zero hA0 Q hq0
    rw [map_add,hzero,add_zero,constantCoeff_C]
    exact hz0

/-- An actual invertible formal parameter, with both composition identities. -/
theorem unit_parameter {n : ℕ} (hn : 0 < n) (u : K⟦X⟧)
    (hu : constantCoeff u ≠ 0) :
    ∃ P Q : K⟦X⟧, P^n=X^n*u ∧ constantCoeff P=0 ∧ constantCoeff Q=0 ∧
      P.subst Q=X ∧ Q.subst P=X := by
  obtain ⟨R,hr,hr0⟩ := unit_root_series hn u hu
  let P := X * R
  have hp : constantCoeff P=0 := by simp [P]
  have h1 : IsUnit (P.coeff 1) := by
    rw [show P=X*R by rfl,coeff_one_mul]
    simpa using isUnit_iff_ne_zero.mpr hr0
  exact ⟨P,P.substInvOfIsUnit h1,by rw [show P=X*R by rfl,mul_pow,hr],hp,
    P.constantCoeff_substInvOfIsUnit h1,
    P.subst_substInvOfIsUnit_right hp h1,P.subst_substInvOfIsUnit_left hp h1⟩

#print axioms unit_root_series
#print axioms unit_parameter
end
end MF25.ReflectionSixthPacket

namespace MF25.ReflectionSixthPacket
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
variable {K : Type} [Field K]
open Polynomial

section
variable [CharZero K] [IsAlgClosed K]

theorem distinct_roots (n : ℕ) (hn : 0 < n) (u : K) (hu : u ≠ 0) :
    (nthRootsFinset n u).card = n := by
  classical
  let : NeZero (n:K) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  rw [nthRootsFinset_def,←Multiset.toFinset_eq (hζ.nthRoots_nodup hu),Finset.card_mk,
    hζ.card_nthRoots,ite_eq_left (IsAlgClosed.exists_pow_nat_eq u hn)]

def wOrder (i : Fin 4) : ℕ := if i.val<2 then 1 else 7
def branchOrder (i : Fin 4) : ℕ := 2*wOrder i+4-3

theorem orders : branchOrder 0=3 ∧ branchOrder 1=3 ∧
    branchOrder 2=15 ∧ branchOrder 3=15 := by decide

abbrev NormalizedPoints (τ : K) :=
  Σ i : Fin 4, ↥(nthRootsFinset (branchOrder i) (τ^2))

abbrev ThreeLifts {Ω : Type} (F : Ω → K) :=
  Σ x : Ω, ↥(nthRootsFinset 3 (1 / F x))

theorem normalized_count (τ : K) (ht : τ ≠ 0) :
    Fintype.card (NormalizedPoints τ) = 36 := by
  classical
  unfold NormalizedPoints
  rw [Fintype.card_sigma]
  have h (i : Fin 4) : Fintype.card ↥(nthRootsFinset (branchOrder i) (τ^2)) = branchOrder i := by
    rw [Fintype.card_coe]
    exact distinct_roots _ (by unfold branchOrder;omega) _ (pow_ne_zero _ ht)
  simp_rw [h]
  decide +kernel

/-- Count in the original coordinates, provided the change of parameters
on the four branches and the map back to the physical fiber are inverse.
No quotient by the sign of the auxiliary square root is taken. -/
theorem three_lifts_count {Ω : Type} [Fintype Ω] (τ : K) (ht : τ ≠ 0)
    (F : Ω → K) (hF : ∀ x, F x ≠ 0)
    (parameters : ThreeLifts F ≃ NormalizedPoints τ) : Fintype.card Ω=12 := by
  classical
  have h := (Fintype.card_congr parameters).trans (normalized_count τ ht)
  unfold ThreeLifts at h
  rw [Fintype.card_sigma] at h
  have h3 (x : Ω) : Fintype.card ↥(nthRootsFinset 3 (1 / F x)) = 3 := by
    rw [Fintype.card_coe]
    exact distinct_roots _ (by decide) _ (one_div_ne_zero (hF x))
  simp only [h3,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  omega
end

/-- The square root changes the sign of every normalized odd coefficient.
Undoing the odd powers gives the identical raw value. -/
theorem odd_descaling (ρ z : K) (n : ℕ) :
    (-z)/(-ρ)^(2*n+1)=z/ρ^(2*n+1) := by
  rw [pow_succ,pow_mul,neg_sq,mul_neg,neg_div_neg_eq,←pow_mul,←pow_succ]

theorem normalized_odd_change (τ v ρ w : K) :
    τ*v*(-ρ)^3/w = -(τ*v*ρ^3/w) := by ring

#print axioms distinct_roots
#print axioms normalized_count
#print axioms three_lifts_count
#print axioms odd_descaling
#print axioms normalized_odd_change
end
end MF25.ReflectionSixthPacket

namespace MF25.ReflectionSixthPacket
open PowerSeries
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 22000
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

/-- After clearing the denominator, the base variable τ² has order three
or fifteen. The change of coordinate is invertible in the complete local ring. -/
theorem packet_parameter (i : Fin 4) (v : K) (hv : v ≠ 0)
    (w V₀ T : K⟦X⟧)
    (hw : ∃ W : K⟦X⟧, w=X^(wOrder i)*W ∧ constantCoeff W ≠ 0)
    (hV : ∃ U : K⟦X⟧, V₀=X^4*U ∧ constantCoeff U ≠ 0)
    (hT : T*X^3*C v^2=w^2*V₀) :
    ∃ P Q : K⟦X⟧, P^(branchOrder i)=T ∧ constantCoeff P=0 ∧
      constantCoeff Q=0 ∧ P.subst Q=X ∧ Q.subst P=X := by
  obtain ⟨W,rfl,hW⟩ := hw
  obtain ⟨U,rfl,hU⟩ := hV
  let A := W^2*U*(C (v⁻¹))^2
  have ha : constantCoeff A ≠ 0 := by
    simp only [A,map_mul,map_pow,constantCoeff_C]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hW) hU) (pow_ne_zero _ (inv_ne_zero hv))
  have h : T = X^(branchOrder i)*A := by
    apply mul_right_cancel₀ (pow_ne_zero 3 (X_ne_zero (R:=K)))
    have hunit : (C v:K⟦X⟧)^2*(C (v⁻¹))^2=1 := by
      rw [←mul_pow,←map_mul,mul_inv_cancel₀ hv,map_one,one_pow]
    calc
      T*X^3 = T*X^3*C v^2*(C (v⁻¹))^2 := by rw [mul_assoc,hunit,mul_one]
      _ = (X^(wOrder i)*W)^2*(X^4*U)*(C (v⁻¹))^2 := by rw [hT]
      _ = X^(branchOrder i)*A * X^3 := by
        unfold A
        fin_cases i <;> norm_num [wOrder,branchOrder] <;> ring
  obtain ⟨P,Q,hp,h0,h1,h2,h3⟩ := unit_parameter
      (show 0<branchOrder i by unfold branchOrder;omega) A ha
  exact ⟨P,Q,hp.trans h.symm,h0,h1,h2,h3⟩

#print axioms packet_parameter
end
end MF25.ReflectionSixthPacket
