import BReflection.NinthRFInitial
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
set_option maxHeartbeats 3000000
theorem rf_weighted_initial {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) (ρ : K) (hρ : ρ≠0) (hsmall : V ρ<1)
    (q : Fin 9→K) (z : Fin 9→V.valuationSubring)
    (hs : ∀ i,q i=ρ^(rfWeight i)*(z i:K)) (hq : ∀ j,rfEval j q=0) (j : Fin 11) :
    rfInit j (IsLocalRing.residue V.valuationSubring ∘ z)=0 := by
  classical
  let R:=V.valuationSubring
  let r:=IsLocalRing.residue R
  let a : R:=⟨ρ,hsmall.le⟩
  have ha : r a=0 := (IsLocalRing.residue_eq_zero_iff a).mpr ((Valuation.mem_maximalIdeal_iff K V).mpr hsmall)
  let E (t : RFTerm) : ℕ := weightedNatDegree rfWeight t.e-rfMin j
  let F (t : RFTerm) : R := a^(E t)*rfTermEval z t
  have hterm (t : RFTerm) (ht : t∈rfTerms j) : ρ^(rfMin j)*(F t:K)=rfTermEval q t := by
    change ρ^(rfMin j)*R.subtype (a^(E t)*rfTermEval z t)=_
    simp only [rfTermEval,map_mul,map_pow,map_intCast,map_prod]
    change ρ^(rfMin j)*(ρ^(E t)*((t.c:K)*(∏ i,(z i:K)^(t.e i))))=_
    rw [weighted_monomial_scale ρ rfWeight t.e q (fun i=>(z i:K)) hs]
    have hpow : ρ^(rfMin j)*ρ^(E t)=ρ^(weightedNatDegree rfWeight t.e) := by
      rw [←pow_add,Nat.add_sub_of_le (rfMin_valid j t ht)]
    calc
      _ = (ρ^(rfMin j)*ρ^(E t))*((t.c:K)*(∏ i,(z i:K)^(t.e i))) := by ring
      _ = _ := by rw [hpow]; ring
  have hT : ((rfTerms j).map F).sum=0 := by
    apply R.subtype_injective
    rw [map_list_sum,List.map_map,map_zero]
    change ((rfTerms j).map (fun t => (F t:K))).sum=0
    have hscale : ρ^(rfMin j)*((rfTerms j).map (fun t => (F t:K))).sum=0 := by
      rw [←List.sum_map_mul_left]
      change ((rfTerms j).map (fun t=>ρ^(rfMin j)*(F t:K))).sum=0
      rw [List.map_congr_left hterm]
      exact hq j
    exact (mul_eq_zero.mp hscale).resolve_left (pow_ne_zero _ hρ)
  have hred := congrArg r hT
  rw [map_list_sum,List.map_map,map_zero] at hred
  have hmap (t : RFTerm) (ht : t∈rfTerms j) : r (F t)=if weightedNatDegree rfWeight t.e=rfMin j then rfTermEval (r ∘ z) t else 0 := by
    simp only [F,map_mul,map_pow,ha,rfTermEval,map_intCast,map_prod,Function.comp_apply]
    by_cases hh : weightedNatDegree rfWeight t.e=rfMin j
    · simp [E,hh]
    · have hn : E t≠0 := by unfold E; have := rfMin_valid j t ht; omega
      simp [hh,zero_pow hn]
  change ((rfTerms j).map (fun t=>r (F t))).sum=0 at hred
  rw [List.map_congr_left hmap] at hred
  change rfInit j (r ∘ z)=0
  unfold rfInit
  have hl (l : List RFTerm) : ((l.filter (fun t=>weightedNatDegree rfWeight t.e=rfMin j)).map (rfTermEval (r ∘ z))).sum = (l.map (fun t=>if weightedNatDegree rfWeight t.e=rfMin j then rfTermEval (r ∘ z) t else 0)).sum := by
    induction l with
    | nil => rfl
    | cons t l ih => by_cases hh : weightedNatDegree rfWeight t.e=rfMin j <;> simp [hh,ih]
  rw [hl]
  exact hred

theorem rf_second_normalization_impossible {K : Type} {Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) [CharP (IsLocalRing.ResidueField V.valuationSubring) 31]
    (ρ : K) (hρ : ρ≠0) (hsmall : V ρ<1) (q : Fin 9→K) (z : Fin 9→V.valuationSubring)
    (hs : ∀ i,q i=ρ^(rfWeight i)*(z i:K)) (hF : q 2≠0)
    (hq : ∀ j,nrows (Scaled.ofVec (rfVec q)) j=0) (k : Fin 9) (hk : z k=1) : False := by
  have hz := rfInit_mod_axis (IsLocalRing.residue V.valuationSubring ∘ z)
    (rf_weighted_initial V ρ hρ hsmall q z hs (rf_all_zero q hF hq)) k
  simp [hk] at hz
#print axioms rf_second_normalization_impossible
end
end MultiplicationBudget.BReflection.Ninth
