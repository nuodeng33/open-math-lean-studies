module
public import BReflection.WeightedValuationScale
public import Mathlib.Algebra.MvPolynomial.Eval
@[expose] public section
namespace MultiplicationBudget.BReflection
noncomputable section

def weightedNatDegree {ι : Type*} [Fintype ι] (w e : ι→ℕ) : ℕ := ∑ i,w i*e i

theorem weighted_monomial_scale {ι L : Type*} [Fintype ι] [CommRing L]
    (ρ : L) (w e : ι→ℕ) (x z : ι→L) (h : ∀ i,x i=ρ^(w i)*z i) :
    (∏ i,x i^(e i))=ρ^(weightedNatDegree w e)*(∏ i,z i^(e i)) := by
  simp only [h,mul_pow,←pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,weightedNatDegree]

theorem weighted_initial_sum_zero {ι τ L Γ : Type*} [Fintype ι] [Field L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (w : ι→ℕ) (s : Finset τ)
    (a : τ→v.valuationSubring) (e : τ→ι→ℕ) (l : ℕ)
    (hmin : ∀ t∈s,l≤weightedNatDegree w (e t))
    (ρ : L) (hρ0 : ρ≠0) (hρv : v ρ<1)
    (x : ι→L) (z : ι→v.valuationSubring) (hs : ∀ i,x i=ρ^(w i)*(z i:L))
    (hEq : ∑ t∈s,(a t:L)*(∏ i,x i^(e t i))=0) :
    let r:=IsLocalRing.residue v.valuationSubring
    ∑ t∈s.filter (fun t=>weightedNatDegree w (e t)=l),r (a t)*(∏ i,r (z i)^(e t i))=0 := by
  classical
  let V := v.valuationSubring
  let r := IsLocalRing.residue V
  let R : V := ⟨ρ,hρv.le⟩
  have hR : r R=0 := (IsLocalRing.residue_eq_zero_iff R).mpr ((Valuation.mem_maximalIdeal_iff L v).mpr hρv)
  let T : V := ∑ t∈s, R^(weightedNatDegree w (e t)-l)*a t*(∏ i,z i^(e t i))
  have he : (T:L) = ∑ t∈s,ρ^(weightedNatDegree w (e t)-l)*(a t:L)*(∏ i,(z i:L)^(e t i)) := by
    change V.subtype T=_
    simp only [T,map_sum,map_mul,map_pow,map_prod]
    rfl
  have hscale : ρ^l*(T:L)=0 := by
    rw [he,Finset.mul_sum,←hEq]
    refine Finset.sum_congr rfl (fun t ht=>?_)
    rw [weighted_monomial_scale ρ w (e t) x (fun i=>(z i:L)) hs]
    have hpow : ρ^l*ρ^(weightedNatDegree w (e t)-l)=ρ^(weightedNatDegree w (e t)) := by
      rw [←pow_add,Nat.add_sub_of_le (hmin t ht)]
    rw [show ρ^l*(ρ^(weightedNatDegree w (e t)-l)*(a t:L)*(∏ i,(z i:L)^(e t i)))=(ρ^l*ρ^(weightedNatDegree w (e t)-l))*(a t:L)*(∏ i,(z i:L)^(e t i)) by ring,hpow]
    ring
  have hT : T=0 := by
    apply Subtype.ext
    exact (mul_eq_zero.mp hscale).resolve_left (pow_ne_zero _ hρ0)
  have hred := congrArg r hT
  simp only [T,map_sum,map_mul,map_pow,map_prod,map_zero,hR] at hred
  change ∑ t∈s.filter (fun t=>weightedNatDegree w (e t)=l),r (a t)*(∏ i,r (z i)^(e t i))=0
  calc
    _ = ∑ t∈s, (0 : IsLocalRing.ResidueField V)^(weightedNatDegree w (e t)-l)*r (a t)*(∏ i,r (z i)^(e t i)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun t ht=>?_)
      by_cases h : weightedNatDegree w (e t)=l
      · simp [h]
      · have hp : weightedNatDegree w (e t)-l≠0 := by have := hmin t ht; omega
        simp [h,zero_pow hp]
    _ = 0 := hred

theorem weighted_initial_polynomial_zero {ι L Γ : Type*} [Fintype ι] [Field L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (w : ι→ℕ) (P : MvPolynomial ι v.valuationSubring) (l : ℕ)
    (hmin : ∀ d∈P.support,l≤weightedNatDegree w (fun i=>d i))
    (ρ : L) (hρ0 : ρ≠0) (hρv : v ρ<1)
    (x : ι→L) (z : ι→v.valuationSubring) (hs : ∀ i,x i=ρ^(w i)*(z i:L))
    (hEq : P.eval₂ v.valuationSubring.subtype x=0) :
    let r:=IsLocalRing.residue v.valuationSubring
    ∑ d∈P.support.filter (fun d : ι →₀ ℕ=>weightedNatDegree w (fun i=>d i)=l),r (P.coeff d)*(∏ i,r (z i)^(d i))=0 := by
  apply weighted_initial_sum_zero v w P.support P.coeff (fun d i=>d i) l hmin ρ hρ0 hρv x z hs
  rw [MvPolynomial.eval₂_eq'] at hEq
  exact hEq
#print axioms weighted_initial_sum_zero
#print axioms weighted_initial_polynomial_zero
end
end MultiplicationBudget.BReflection
