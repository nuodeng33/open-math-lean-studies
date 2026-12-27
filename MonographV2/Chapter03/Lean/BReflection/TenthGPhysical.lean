import BReflection.TenthGChart
import BReflection.AdicPriority
import BReflection.NinthPhysicalNorm
namespace MultiplicationBudget.BReflection.TenthG
noncomputable section
open Polynomial
open MultiplicationBudget.BReflection.Ninth (Term termEval evalTerms evalTerms_map)
set_option maxHeartbeats 3000000
def boundedIdx : Fin 7→Fin 10 := ![0,2,8,1,4,3,5]
def evenIdx : Fin 4→Fin 10 := ![1,4,3,5]
theorem physical_scale {K : Type*} [CommRing K] (ρ : K) (x q : Fin 10→K) (h : ∀ i,x i=ρ^(wt i)*q i) (j : Fin 9) :
    evalTerms (terms j) x=ρ^(rowWt j)*evalTerms (terms j) q := by
  have ht (t : Term) (hm : t∈terms j) : termEval x t=ρ^(rowWt j)*termEval q t := by
    unfold termEval
    rw [weighted_monomial_scale ρ wt t.e x q h,(terms_valid j t hm).1]
    ring
  unfold evalTerms
  rw [List.map_congr_left ht,List.sum_map_mul_left]
theorem actual_physical_normalization {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S] [Field K] [CharZero K]
    [Algebra S K] [IsFractionRing S K] (v : IsDedekindDomain.HeightOneSpectrum S) (x : Fin 10→K)
    (hA : x 0≠0) (h6 : x 6=0) (h9 : x 9=0) (heq : ∀ j,evalTerms (terms j) x=0) :
    ∃ k : Fin 7, ∃ p : K[X], ∃ hp : Irreducible p,
      letI : Fact (Irreducible p):=⟨hp⟩
      letI : FiniteDimensional K (AdjoinRoot p):=(AdjoinRoot.powerBasis hp.ne_zero).finite
      letI : IsDedekindDomain (integralClosure S (AdjoinRoot p)):=integralClosure.isDedekindDomain S K _
      letI : IsFractionRing (integralClosure S (AdjoinRoot p)) (AdjoinRoot p):=IsIntegralClosure.isFractionRing_of_finite_extension S K _ _
      ∃ W : IsDedekindDomain.HeightOneSpectrum (integralClosure S (AdjoinRoot p)),
        let V:=W.valuation (AdjoinRoot p)
        (v.valuation K).HasExtension V ∧ W.asIdeal.LiesOver v.asIdeal ∧
        ∃ Q : Fin 10→AdjoinRoot p,
          Q 0≠0 ∧ Q 6=0 ∧ Q 9=0 ∧ (∀ j,evalTerms (terms j) Q=0) ∧
          (∀ i : Fin 7,V (Q (boundedIdx i))≤1) ∧ Q (boundedIdx k)=1 ∧
          ∀ i : Fin 7,i<k→ V (Q (boundedIdx i))<1 := by
  classical
  obtain ⟨k,hk,p,hp,W,hV,hW,hroot,hρ,_,z,hz,hzk,hprior⟩:=weighted_adic_priority_exists v (wt ∘ boundedIdx)
    (by intro i; fin_cases i <;> decide) (x ∘ boundedIdx) ⟨0,by simpa [boundedIdx] using hA⟩
  let : Fact (Irreducible p):=⟨hp⟩
  let L:=AdjoinRoot p
  let : FiniteDimensional K L:=(AdjoinRoot.powerBasis hp.ne_zero).finite
  let : IsDedekindDomain (integralClosure S L):=integralClosure.isDedekindDomain S K L
  let : IsFractionRing (integralClosure S L) L:=IsIntegralClosure.isFractionRing_of_finite_extension S K L _
  let V:=W.valuation L
  let ρ:=AdjoinRoot.root p
  let Q : Fin 10→L:=fun i=>algebraMap K L (x i)/ρ^(wt i)
  have hs (i : Fin 10) : algebraMap K L (x i)=ρ^(wt i)*Q i := by dsimp [Q]; field_simp [ρ,hρ]
  have hQ (i : Fin 7) : Q (boundedIdx i)=(z i:L) := by
    dsimp [Q]; rw [show algebraMap K L (x (boundedIdx i))=ρ^(wt (boundedIdx i))*(z i:L) from hz i]
    field_simp [ρ,hρ]
  have heq' (j : Fin 9) : evalTerms (terms j) (fun i=>algebraMap K L (x i))=0 := by
    have h:=congrArg (algebraMap K L) (heq j)
    rw [evalTerms_map,map_zero] at h; exact h
  have hQeq (j : Fin 9) : evalTerms (terms j) Q=0 := by
    have h:=physical_scale ρ _ Q hs j
    rw [heq' j] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hρ)
  refine ⟨k,p,hp,W,hV,hW,Q,?_,?_,?_,hQeq,?_,?_,?_⟩
  · apply div_ne_zero _ (pow_ne_zero _ hρ)
    exact fun h=>hA ((algebraMap K L).injective (h.trans (map_zero _).symm))
  · simp [Q,h6]
  · simp [Q,h9]
  · intro i; rw [hQ]; exact (z i).property
  · rw [hQ,hzk]; rfl
  · intro i hi; rw [hQ]; exact hprior i hi
#print axioms physical_scale
#print axioms actual_physical_normalization
end
end MultiplicationBudget.BReflection.TenthG
