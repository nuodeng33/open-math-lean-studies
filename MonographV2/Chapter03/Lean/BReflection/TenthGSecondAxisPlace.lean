import BReflection.TenthGSecondAxisData
import ABCArchive.ReflectionFreeTenthG
namespace MultiplicationBudget.BReflection.TenthG
open MultiplicationBudget.BReflection.Ninth (Term termEval evalTerms chartVal digitCheck packedRow packed_archive_zero)
noncomputable section
set_option maxHeartbeats 3000000
theorem axis_weighted_initial {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) (ρ : K) (hρ : ρ≠0) (hsmall : V ρ<1)
    (q : Fin 10→K) (z : Fin 10→V.valuationSubring)
    (hs : ∀ i,q i=ρ^(axisWeight i)*(z i:K)) (hq : ∀ j,axisEval j q=0) (j : Fin 9) :
    axisInit j (IsLocalRing.residue V.valuationSubring ∘ z)=0 := by
  classical
  let R:=V.valuationSubring
  let r:=IsLocalRing.residue R
  let a : R:=⟨ρ,hsmall.le⟩
  have ha : r a=0 := (IsLocalRing.residue_eq_zero_iff a).mpr ((Valuation.mem_maximalIdeal_iff K V).mpr hsmall)
  let E (t : Term) : ℕ := weightedNatDegree axisWeight t.e-axisMin j
  let F (t : Term) : R := a^(E t)*termEval z t
  have hterm (t : Term) (ht : t∈axisTerms j) : ρ^(axisMin j)*(F t:K)=termEval q t := by
    change ρ^(axisMin j)*R.subtype (a^(E t)*termEval z t)=_
    simp only [termEval,map_mul,map_pow,map_intCast,map_prod]
    change ρ^(axisMin j)*(ρ^(E t)*((t.c:K)*(∏ i,(z i:K)^(t.e i))))=_
    rw [weighted_monomial_scale ρ axisWeight t.e q (fun i=>(z i:K)) hs]
    have hpow : ρ^(axisMin j)*ρ^(E t)=ρ^(weightedNatDegree axisWeight t.e) := by
      rw [←pow_add,Nat.add_sub_of_le (axisMin_valid j t ht)]
    calc
      _ = (ρ^(axisMin j)*ρ^(E t))*((t.c:K)*(∏ i,(z i:K)^(t.e i))) := by ring
      _ = _ := by rw [hpow]; ring
  have hT : ((axisTerms j).map F).sum=0 := by
    apply R.subtype_injective
    rw [map_list_sum,List.map_map,map_zero]
    change ((axisTerms j).map (fun t => (F t:K))).sum=0
    have hscale : ρ^(axisMin j)*((axisTerms j).map (fun t => (F t:K))).sum=0 := by
      rw [←List.sum_map_mul_left]
      change ((axisTerms j).map (fun t=>ρ^(axisMin j)*(F t:K))).sum=0
      rw [List.map_congr_left hterm]
      exact hq j
    exact (mul_eq_zero.mp hscale).resolve_left (pow_ne_zero _ hρ)
  have hred := congrArg r hT
  rw [map_list_sum,List.map_map,map_zero] at hred
  have hmap (t : Term) (ht : t∈axisTerms j) : r (F t)=if weightedNatDegree axisWeight t.e=axisMin j then termEval (r ∘ z) t else 0 := by
    simp only [F,map_mul,map_pow,ha,termEval,map_intCast,map_prod,Function.comp_apply]
    by_cases hh : weightedNatDegree axisWeight t.e=axisMin j
    · simp [E,hh]
    · have hn : E t≠0 := by unfold E; have := axisMin_valid j t ht; omega
      simp [hh,zero_pow hn]
  change ((axisTerms j).map (fun t=>r (F t))).sum=0 at hred
  rw [List.map_congr_left hmap] at hred
  change axisInit j (r ∘ z)=0
  unfold axisInit evalTerms
  have hl (l : List Term) : ((l.filter (fun t=>weightedNatDegree axisWeight t.e=axisMin j)).map (termEval (r ∘ z))).sum = (l.map (fun t=>if weightedNatDegree axisWeight t.e=axisMin j then termEval (r ∘ z) t else 0)).sum := by
    induction l with
    | nil => rfl
    | cons t l ih => by_cases hh : weightedNatDegree axisWeight t.e=axisMin j <;> simp [hh,ih]
  rw [hl]
  exact hred


def axisSlot : Fin 10→Fin (10+2) := ![2,3,4,5,6,7,8,9,10,11]
theorem axis_initial_active_zero {K : Type*} [Field K] [CharP K 31] (z : Fin 10→K) (hz : ∀ j,axisInit j z=0) : ∀ i : Fin 10,i≠3→ i≠6→ i≠9→ z i=0 := by
  let x : ℕ→K:=fun i=>if hi:i<10 then z ⟨i,hi⟩ else 0
  have he : chartVal x ∘ axisSlot=z := by funext i; fin_cases i <;> rfl
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31

  have e0 := packed_archive_zero axisSlot ((axisTerms 0).filter (fun t=>weightedNatDegree axisWeight t.e=axisMin 0)) x [(6,7),(36,12),(66,7),(96,22)] (by decide +kernel) (by decide +kernel) (by simpa only [he,axisInit] using hz 0)
  have e1 := packed_archive_zero axisSlot ((axisTerms 1).filter (fun t=>weightedNatDegree axisWeight t.e=axisMin 1)) x [(4,4),(34,15),(64,22),(1048576,8)] (by decide +kernel) (by decide +kernel) (by simpa only [he,axisInit] using hz 1)
  have e2 := packed_archive_zero axisSlot ((axisTerms 2).filter (fun t=>weightedNatDegree axisWeight t.e=axisMin 2)) x [(6,8),(36,27),(66,8),(96,3),(1099511627776,2)] (by decide +kernel) (by decide +kernel) (by simpa only [he,axisInit] using hz 2)
  have e3 := packed_archive_zero axisSlot ((axisTerms 3).filter (fun t=>weightedNatDegree axisWeight t.e=axisMin 3)) x [(40,29),(70,24),(100,21),(130,3),(160,30),(1024,1),(33554438,24),(33554468,19),(33554498,24),(33554528,9)] (by decide +kernel) (by decide +kernel) (by simpa only [he,axisInit] using hz 3)
  have e4 := packed_archive_zero axisSlot ((axisTerms 4).filter (fun t=>weightedNatDegree axisWeight t.e=axisMin 4)) x [(6,26),(36,25),(66,13),(96,4),(34359738368,2)] (by decide +kernel) (by decide +kernel) (by simpa only [he,axisInit] using hz 4)
  have e7 := packed_archive_zero axisSlot ((axisTerms 7).filter (fun t=>weightedNatDegree axisWeight t.e=axisMin 7)) x [(8,7),(38,10),(68,26),(98,23),(128,30),(33554436,4),(33554466,18),(33554496,25),(67108864,28),(34359738370,6),(34359738400,27)] (by decide +kernel) (by decide +kernel) (by simpa only [he,axisInit] using hz 7)
  have e8 := packed_archive_zero axisSlot ((axisTerms 8).filter (fun t=>weightedNatDegree axisWeight t.e=axisMin 8)) x [(8,19),(38,8),(68,28),(98,30),(128,3),(33554466,9),(33554496,9),(67108864,22),(34359738370,14),(34359738400,20)] (by decide +kernel) (by decide +kernel) (by simpa only [he,axisInit] using hz 8)
  norm_num [evalSPoly,evalMKey,x] at e0 e1 e2 e3 e4 e7 e8
  let A:= (z 0)^2
  let d:=z 1
  let t:=z 5
  have hcub : 7*A^3+12*A^2*d+7*A*d^2+22*d^3=0 := by
    dsimp [A,d]; linear_combination e0
  have hf : 22*A^4+18*A^3*d+6*A^2*d^2+4*A^2*t+6*A*d^3+18*A*d*t+7*d^4+25*d^2*t+28*t^2=0 := by
    dsimp [A,d,t]
    linear_combination e7-16*(27*z 1+6*(z 0)^2)*e4-(-81*(z 0)^8-440*(z 0)^6*z 1-388*(z 0)^4*(z 1)^2-6*(z 0)^2*z 7-193*(z 0)^2*(z 1)^3-27*z 7*z 1-55*(z 1)^4)*hp
  have hg : 23*A^4+7*A^3*d+28*A^2*d^2+27*A*d^3+9*A*d*t+25*d^4+9*d^2*t+22*t^2=0 := by
    dsimp [A,d,t]
    linear_combination e8-16*(14*(z 0)^2+20*z 1)*e4-(-188*(z 0)^8-449*(z 0)^6*z 1-352*(z 0)^4*(z 1)^2-14*(z 0)^2*z 7-163*(z 0)^2*(z 1)^3-20*z 7*z 1-42*(z 1)^4)*hp
  obtain ⟨hA,hd,ht⟩:=MF25.ReflectionFreeTenthG.only_zero A d t hcub hf hg
  have ha : z 0=0 := by by_contra h; exact pow_ne_zero 2 h hA
  have hd' : z 1=0:=hd
  have ht' : z 5=0:=ht
  simp only [ha,hd',ht',mul_zero] at e1 e2 e3 e4
  have hx : z 4=0 := by linear_combination 4*e1-z 4*hp
  have hs : z 8=0 := by linear_combination 16*e2-z 8*hp
  have hc : z 7=0 := by linear_combination 16*e4-z 7*hp
  have hh : z 2=0 := by linear_combination e3
  intro i h3 h6 h9
  fin_cases i <;> first | exact ha | exact hd' | exact hh | exact False.elim (h3 rfl) | exact hx | exact ht' | exact False.elim (h6 rfl) | exact hc | exact hs | exact False.elim (h9 rfl)
#print axioms axis_weighted_initial
#print axioms axis_initial_active_zero
end
end MultiplicationBudget.BReflection.TenthG
