import SecondPoleLinkPeakDirectionAffine
import BReflection.WeightedOriginalResidue

/- Normalize the odd four-vector before reducing modulo 31. Only the
seven even entries need to be integral on the finite chart. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

def direction (t : K) (x : Fin 11→K) (i : Fin 11) := t^(weight i)*x i

theorem normalize (V : Valuation K Γ) (x : Fin 11→K)
    (even : ∀ i : Fin 11, i.val<7 → V (x i)≤1)
    (live : ∃ i : Fin 11, 7 ≤ i.val ∧ x i≠0) :
    ∃ t : K, (∀ i, V (direction t x i)≤1) ∧
      ∃ i : Fin 11, 7 ≤ i.val ∧ direction t x i=1 := by
  let F := Finset.univ.filter (fun i : Fin 11=>7 ≤ i.val)
  obtain ⟨i,hi,ni⟩ := live
  have ii : i∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image F (fun a=>V (x a)) ⟨i,ii⟩
  have jj := (Finset.mem_filter.mp hj).2
  have p := (V.pos_iff.mpr ni).trans_le (h i ii)
  refine ⟨(x j)⁻¹,?_,j,jj,?_⟩
  · intro k
    by_cases e : k.val<7
    · simpa [direction,weight,e] using even k e
    have hk : k∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ k,le_of_not_gt e⟩
    have hh := h k hk
    rw [direction,weight,ite_eq_right e,pow_one,map_mul,map_inv₀]
    exact (inv_mul_le_iff₀ p).mpr (hh.trans_eq (mul_one _).symm)
  rw [direction,weight,ite_eq_right (not_lt.mpr jj),pow_one,inv_mul_cancel₀ (V.pos_iff.mp p)]

theorem reduce_integral (V : Valuation K Γ) (x : Fin 11→K)
    (eq : ∀ i,evalTerms (polys i) x=0) (t : K)
    (bound : ∀ i,V (direction t x i)≤1) :
    ∃ y : Fin 11→V.valuationSubring, (∀ i,(y i:K)=direction t x i) ∧
      ∀ i,evalTerms (polys i) (residue V.valuationSubring ∘ y)=0 := by
  let y : Fin 11→V.valuationSubring := fun i=>⟨direction t x i,bound i⟩
  refine ⟨y,fun _=>rfl,?_⟩
  have common (j : Fin 11) : evalTerms (polys j) y=0 := by
    apply (show Function.Injective V.valuationSubring.subtype from Subtype.val_injective)
    rw [map_zero,Balanced.evalTerms_map]
    exact (direction_scale t x j).trans (by rw [eq,mul_zero])
  intro i
  rw [←Balanced.evalTerms_map,common,map_zero]

theorem pole_of_point (finished : ∀ {K : Type} [CommRing K] [Algebra (ZMod 31) K] (x : ℕ→K),
      (∀ u∈TransferWide.Reduction.Case193.orig.take 11,
        TransferWide.evalSPoly 11 x (TransferWide.unpackSPoly 2502 u)=0) →
      x 10=0 ∧ x 9=0 ∧ x 8=0 ∧ x 7=0)
    (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31]
    (x : Fin 11→K) (eq : ∀ i,evalTerms (polys i) x=0)
    (live : ∃ i : Fin 11, 7 ≤ i.val ∧ x i≠0) :
    ∃ i : Fin 11, i.val<7 ∧ 1<V (x i) := by
  by_contra! finite
  obtain ⟨t,b,i,hi,ux⟩ := normalize V x finite live
  obtain ⟨y,k,e⟩ := reduce_integral V x eq t b
  let _ : Algebra (ZMod 31) (ResidueField V.valuationSubring) :=
    (ZMod.castHom (dvd_refl 31) (ResidueField V.valuationSubring)).toAlgebra
  let z := residue V.valuationSubring ∘ y
  obtain ⟨z7,z8,z9,z10⟩ := affine finished z e
  have zy : y i=1 := Subtype.ext ((k i).trans ux)
  have one : z i=1 := by rw [show z i=residue V.valuationSubring (y i) from rfl,zy,map_one]
  have h : i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 := by omega
  rcases h with h|h|h|h
  · exact zero_ne_one (z7.symm.trans ((congrArg z (show i=7 from Fin.ext h).symm).trans one))
  · exact zero_ne_one (z8.symm.trans ((congrArg z (show i=8 from Fin.ext h).symm).trans one))
  · exact zero_ne_one (z9.symm.trans ((congrArg z (show i=9 from Fin.ext h).symm).trans one))
  exact zero_ne_one (z10.symm.trans ((congrArg z (show i=10 from Fin.ext h).symm).trans one))

theorem pole_of_equations (finished : ∀ {K : Type} [CommRing K] [Algebra (ZMod 31) K] (x : ℕ→K),
      (∀ u∈TransferWide.Reduction.Case193.orig.take 11,
        TransferWide.evalSPoly 11 x (TransferWide.unpackSPoly 2502 u)=0) →
      x 10=0 ∧ x 9=0 ∧ x 8=0 ∧ x 7=0)
    [Algebra ℚ K] (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31]
    (x : ℕ→K) (h : ∀ i, evalR 42 x (equations i)=0)
    (live : x 7≠0 ∨ x 8≠0 ∨ x 9≠0) :
    ∃ i : Fin 11, i.val<7 ∧ 1<V (x i.val) := by
  refine pole_of_point finished V (fun i=>x i.val) (integral_eq x h) ?_
  rcases live with w|b|g
  · exact ⟨7,by decide,w⟩
  · exact ⟨8,by decide,b⟩
  exact ⟨9,by decide,g⟩

#print axioms direction
#print axioms normalize
#print axioms reduce_integral
#print axioms pole_of_point
#print axioms pole_of_equations

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
