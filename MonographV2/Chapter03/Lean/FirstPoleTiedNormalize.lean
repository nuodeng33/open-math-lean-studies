import FirstPoleTiedTable
import BReflection.AdicPriority
import BReflection.WeightedOriginalResidue
import FirstPeakOddPlace31

/-! The physical normalization may enlarge the number field. Only the original residue
of f/(a*x) is needed in the corner obstruction. -/
namespace MultiplicationBudget.BReflection.Balanced
open Polynomial IsLocalRing
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 42000

def boundedIdx : Fin 9 → Fin 11 := ![0,1,4,10,3,9,2,5,6]
def oddIdx : Fin 3 → Fin 11 := ![1,4,10]
def midIdx : Fin 3 → Fin 11 := ![0,3,9]

theorem physical_scale {K : Type*} [CommRing K] (ρ : K) (x q : Fin 11→K) (h : ∀ i,x i=ρ^(wt i)*q i) (j : Fin 11) :
    evalTerms (terms j) x=ρ^(rowWt j)*evalTerms (terms j) q := by
  have ht (t : Term) (hm : t∈terms j) : termEval x t=ρ^(rowWt j)*termEval q t := by
    unfold termEval
    rw [weighted_monomial_scale ρ wt t.e x q h,(terms_valid j t hm).1]
    ring
  unfold evalTerms
  rw [List.map_congr_left ht,List.sum_map_mul_left]

variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]

def inherited (V : Valuation E Γ) (x : Fin 11 → E) :=
  ∀ z : V.valuationSubring, (z:E)=x 3/(x 0*x 5) →
    (2*residue V.valuationSubring z+8)^2≠6

theorem original_guard {K Δ : Type} [Field K] [Algebra K E]
    [LinearOrderedCommGroupWithZero Δ] (v : Valuation K Δ) (V : Valuation E Γ)
    [v.HasExtension V] (ns : ¬IsSquare (6:ResidueField v.valuationSubring)) (x : Fin 11 → K)
    (ρ : E) (hρ : ρ≠0) (Q : Fin 11 → E)
    (h : ∀ i,algebraMap K E (x i)=ρ^(wt i)*Q i) : inherited V Q := by
  intro z hz
  let a := x 3/(x 0*x 5)
  have ha : algebraMap K E a=(z:E) := by
    rw [hz,show a=x 3/(x 0*x 5) from rfl,map_div₀,map_mul,h,h,h]
    change ρ^6*Q 3/(ρ^2*Q 0*(ρ^4*Q 5))=_
    rw [show ρ^2*Q 0*(ρ^4*Q 5)=ρ^6*(Q 0*Q 5) by ring]
    exact mul_div_mul_left _ _ (pow_ne_zero 6 hρ)
  let u : v.valuationSubring :=
    ⟨a,(Valuation.HasExtension.val_map_le_one_iff v V a).mp (by rw [ha];exact z.property)⟩
  have lift : algebraMap v.valuationSubring V.valuationSubring u=z := Subtype.ext ha
  have t := original_residue_nonsquare_reflect v V _ ns (2*residue _ u+8)
  rw [map_add,map_mul,map_ofNat,map_ofNat,map_ofNat,
      Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap v V,lift] at t
  exact t

structure Physical (V : Valuation E Γ) (k : Fin 9) (x : Fin 11 → E) : Prop where
  a : x 0≠0
  b : x 1≠0
  eq : ∀ j,evalTerms (terms j) x=0
  bound : ∀ i : Fin 9,V (x (boundedIdx i))≤1
  pivot : x (boundedIdx k)=1
  prior : ∀ i : Fin 9,i<k → V (x (boundedIdx i))<1
  guard : inherited V x

inductive Normalized : Prop where
  | intro {E Γ : Type} [Field E] [CharZero E] [LinearOrderedCommGroupWithZero Γ]
      (V : Valuation E Γ) (hp : CharP (ResidueField V.valuationSubring) 31)
      (k : Fin 9) (x : Fin 11 → E) (phys : Physical V k x) : Normalized

theorem normalize {S K : Type} [CommRing S] [IsDedekindDomain S] [Field K] [CharZero K]
    [Algebra S K] [IsFractionRing S K] (v : IsDedekindDomain.HeightOneSpectrum S)
    (x : Fin 11 → K) (hA : x 0≠0) (hB : x 1≠0)
    (heq : ∀ j,evalTerms (terms j) x=0)
    (hc : CharP (ResidueField (v.valuation K).valuationSubring) 31)
    (ns : ¬IsSquare (6:ResidueField (v.valuation K).valuationSubring)) : Normalized := by
  classical
  obtain ⟨k,_,p,hp,W,hV,_,_,hρ,_,z,hz,hzk,hprior⟩:=weighted_adic_priority_exists v (wt ∘ boundedIdx)
    (by intro i; fin_cases i <;> decide) (x ∘ boundedIdx) ⟨0,by simpa [boundedIdx] using hA⟩
  let : Fact (Irreducible p):=⟨hp⟩
  let L:=AdjoinRoot p
  let : FiniteDimensional K L:=(AdjoinRoot.powerBasis hp.ne_zero).finite
  let : IsDedekindDomain (integralClosure S L):=integralClosure.isDedekindDomain S K L
  let : IsFractionRing (integralClosure S L) L:=IsIntegralClosure.isFractionRing_of_finite_extension S K L _
  let V:=W.valuation L
  let ρ:=AdjoinRoot.root p
  let Q : Fin 11→L:=fun i=>algebraMap K L (x i)/ρ^(wt i)
  have hs (i : Fin 11) : algebraMap K L (x i)=ρ^(wt i)*Q i := by dsimp [Q]; field_simp [ρ,hρ]
  have hQ (i : Fin 9) : Q (boundedIdx i)=(z i:L) := by
    dsimp [Q]; rw [show algebraMap K L (x (boundedIdx i))=ρ^(wt (boundedIdx i))*(z i:L) from hz i]
    field_simp [ρ,hρ]
  have heq' (j : Fin 11) : evalTerms (terms j) (fun i=>algebraMap K L (x i))=0 := by
    have h:=congrArg (algebraMap K L) (heq j)
    rw [evalTerms_map,map_zero] at h; exact h
  have hQeq (j : Fin 11) : evalTerms (terms j) Q=0 := by
    have h:=physical_scale ρ _ Q hs j
    rw [heq' j] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hρ)
  let : (v.valuation K).HasExtension V := hV
  let : CharP (ResidueField (v.valuation K).valuationSubring) 31 := hc
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hchar : CharP (ResidueField V.valuationSubring) 31 :=
    charP_of_injective_ringHom (algebraMap (ResidueField (v.valuation K).valuationSubring)
      (ResidueField V.valuationSubring)).injective 31
  refine .intro V hchar k Q ⟨?_,?_,hQeq,?_,?_,?_,original_guard (v.valuation K) V ns x ρ hρ Q hs⟩
  · apply div_ne_zero _ (pow_ne_zero _ hρ)
    exact fun h=>hA ((algebraMap K L).injective (h.trans (map_zero _).symm))
  · apply div_ne_zero _ (pow_ne_zero _ hρ)
    exact fun h=>hB ((algebraMap K L).injective (h.trans (map_zero _).symm))
  · intro i; rw [hQ]; exact (z i).property
  · rw [hQ,hzk]; rfl
  · intro i hi; rw [hQ]; exact hprior i hi

#print axioms physical_scale
#print axioms original_guard
#print axioms normalize
end
end MultiplicationBudget.BReflection.Balanced
