import FirstPoleCube
import FirstPoleChart
import FirstPoleSign

/-! Membership in the normalized packet depends on the twelve strict
inequalities in the original function field. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Polynomial MF25.BGenericSquare BRowBridge StagesB
open MF25.ReflectionSixthPacket.Chart
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000

variable {E K : Type} [Field E] [Field K]

def entryTest (small : E → Prop) (h : E) (x : Raw E) : Prop :=
  let y := cubicRows h x
  x.F ≠ 0 ∧ x.G ≠ 0 ∧ x.alpha ≠ 0 ∧ small x.F⁻¹ ∧
  small y.a ∧ small y.b ∧ small y.d ∧ small y.s ∧ small y.V ∧
  small y.e ∧ small y.t ∧ small y.p ∧ small y.c ∧ small y.r ∧ small y.w

theorem entryTest_map (s : E → Prop) (t : K → Prop) (φ : E →+* K)
    (hφ : ∀ a, t (φ a) ↔ s a) (h : E) (x : Raw E) :
    entryTest t (φ h) (sendRaw φ x) ↔ entryTest s h x := by
  have ne (a : E) : φ a ≠ 0 ↔ a ≠ 0 := map_ne_zero_iff _ φ.injective
  simp only [entryTest,cubicRows,sendRaw,ne]
  have pull (a : E) := (hφ a).symm
  simp only [pull,map_div₀,map_mul,map_sub,map_pow,map_inv₀,map_ofNat]

def signed (σ : E ≃+* E) (x : Raw E) :=
  σ x.a=x.a ∧ σ x.b= -x.b ∧ σ x.d=x.d ∧ σ x.F=x.F ∧ σ x.G= -x.G ∧
  σ x.alpha=x.alpha ∧ σ x.t=x.t ∧ σ x.c=x.c ∧ σ x.s=x.s ∧ σ x.r= -x.r ∧ σ x.P= -x.P

theorem entryTest_sign (s : E → Prop) (σ : E ≃+* E)
    (h : E) (hs : σ h = -h) (x : Raw E) (hx : signed σ x) :
    entryTest (fun a => s (σ a)) h x ↔ entryTest s h x := by
  obtain ⟨a,b,d,f,g,t₁,t,c,v,r,p⟩ := hx
  simp only [entryTest,cubicRows,map_div₀,map_mul,map_sub,map_pow,map_inv₀,map_ofNat,
    hs,a,b,d,f,g,t₁,t,c,v,r,p,neg_sq,(show Odd 3 from ⟨1,rfl⟩).neg_pow,
    mul_neg,neg_div_neg_eq]


lemma align_raw [CharZero E] (σ : E ≃+* E) (z : AffineB.Labels E)
    (hq : ∀ a : ℚ,(signGrade σ).pure 0 (algebraMap ℚ E a))
    (hal : Aligned (signGrade σ) z) : signed σ (originalRows z) := by
  have H := signal (signGrade σ) hq z hal
  norm_num [signGrade] at H
  exact H

theorem source_signed : signed (fractionSign P31) sourceRows :=
  align_raw _ _ rational_fixed aligned_physical

lemma odd29 (σ : E ≃+* E) (a : E) (ha : (signGrade σ).pure 29 a) : σ a = -a := by
  norm_num [signGrade] at ha
  exact ha

theorem source_label_sign : fractionSign P31 sourceLabel = -sourceLabel := by
  rw [sourceLabel,←true_unscaledOne]
  exact odd29 _ _ (good_F _ aligned_physical 29)

theorem entry_invariant (s : PencilSource → Prop) :
    entryTest (fun a => s (fractionSign P31 a)) sourceLabel sourceRows ↔
    entryTest s sourceLabel sourceRows :=
  entryTest_sign s _ _ source_label_sign _ source_signed

#print axioms entryTest_map
#print axioms entryTest_sign
#print axioms source_signed
#print axioms source_label_sign
#print axioms entry_invariant
end
end MultiplicationBudget.BReflection.GeometricMass
