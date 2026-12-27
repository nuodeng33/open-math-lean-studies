import FirstPoleTermPlane
import FirstPoleFinite

/-! Estimates in the chart where the scaled constant of the
octic is larger than both one and the scaled fourth coefficient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 20000

variable {K : Type} [Field K]

theorem scale_remainder {B : K[X]} (hb : Centered B 8) (P : K[X]) (a : K) :
    (C a*P)%ₘB = C a*(P%ₘB) := by
  have h := rem_bound (p:=P) hb.monic hb.degree (by decide)
  have h1 : (C a*(P%ₘB)).natDegree≤7 :=
    (natDegree_C_mul_le ..).trans (by omega)
  have e : C a*P=C a*(P%ₘB)+B*(C a*(P/ₘB)) := by
    linear_combination -C a * (modByMonic_add_div P B)
  have t : (C a*(P%ₘB))%ₘB=C a*(P%ₘB) := (modByMonic_eq_self_iff hb.monic).mpr
    (degree_lt_of_bound h1 hb.monic hb.degree (by decide))
  have r := congrArg (fun Q : K[X] => Q%ₘB) e
  change (C a*P)%ₘB=(C a*(P%ₘB)+B*(C a*(P/ₘB)))%ₘB at r
  rwa [add_modByMonic,t,self_mul_modByMonic hb.monic,add_zero] at r

theorem dominant_transform {T V W L U B R : K[X]} {x b a p : K}
    (hB : Centered B 8) (hW : Centered W 4)
    (hL : L.natDegree≤6) (ht : T=L+V*W)
    (hv : V-B=C x*U+C b)
    (hl : lowSpace ((R+T*(C a*U+C p))%ₘB))
    (i : ℕ) (hi : i=3 ∨ i=5 ∨ i=6) :
    0=(R%ₘB).coeff i+a*((T*U)%ₘB).coeff i+p*(L.coeff i+x*((U*W)%ₘB).coeff i) := by
  have eq : T=L+C b*W+C x*(U*W)+B*W := by
    linear_combination ht+W*hv
  have l0 : (L+C b*W).natDegree≤6 :=
    bound_add_same hL ((natDegree_C_mul_le ..).trans (hW.degree.le.trans (by decide)))
  have l1 : (L+C b*W)%ₘB=L+C b*W := (modByMonic_eq_self_iff hB.monic).mpr
    (degree_lt_of_bound l0 hB.monic hB.degree (by decide))
  have rem : T%ₘB=L+C b*W+C x*((U*W)%ₘB) := by
    rw [eq,add_modByMonic,self_mul_modByMonic hB.monic,add_zero,add_modByMonic,l1,
      scale_remainder hB]
  have w0 : W.coeff i=0 := by
    rcases hi with rfl|rfl|rfl
    · exact hW.prev (by decide)
    · exact coeff_eq_zero_above hW.degree.le (by decide)
    exact coeff_eq_zero_above hW.degree.le (by decide)
  have zero : ((R+T*(C a*U+C p))%ₘB).coeff i=0 := by
    rcases hi with rfl|rfl|rfl
    · exact hl.2
    · exact coeff_eq_zero_above hl.1 (by decide)
    exact coeff_eq_zero_above hl.1 (by decide)
  rw [show R+T*(C a*U+C p)=R+C a*(T*U)+C p*T by ring,
    add_modByMonic,add_modByMonic,scale_remainder hB,scale_remainder hB,rem,
    coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_add,coeff_add,coeff_C_mul,
    coeff_C_mul,w0,mul_zero,add_zero] at zero
  exact zero.symm

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

theorem dominant_small {R M L N a b x ρ : K} (eq : 0=R+a*M+b*(L+x*N))
    (hb : 1 < v b) (ha : v a < v b) (hx : v x<1)
    (r : v (R/ρ)≤1) (m : v (M/ρ)≤1) (n : v (N/ρ)≤1) : v (L/ρ)<1 := by
  have big : v (a*(M/ρ)) < v b := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le m).trans_lt ha
  have h : v (b*(L/ρ+x*(N/ρ))) < v b := by
    rw [show b*(L/ρ+x*(N/ρ))= -(R/ρ+a*(M/ρ)) by linear_combination -ρ⁻¹*eq,
      v.map_neg]
    exact v.map_add_lt (r.trans_lt hb) big
  have sl : v (L/ρ+x*(N/ρ))<1 := by
    rw [map_mul] at h
    by_contra! bad
    exact (not_le.mpr h) (le_mul_of_one_le_right zero_le bad)
  have sn : v (x*(N/ρ))<1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le n).trans_lt hx
  have sm := v.map_sub_lt sl sn
  rwa [add_sub_cancel_right] at sm

#print axioms scale_remainder
#print axioms dominant_transform
#print axioms dominant_small
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
