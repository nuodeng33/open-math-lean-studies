import SecondPoleLinkPeakDirectionAgreement

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

theorem transfer (i : Fin 11) :
    scaleRat 2592 (equations i)=GeometricMass.Peak.Integer.rat (codes i) ∧
    (codes i).all (fun t => decide (t.1<64^11))=true ∧
    (polys i).all (isLinear i)=true ∧
    Balanced.digitCheck (n:=11) slots (polys i)=true ∧
    Balanced.packedRow (n:=11) slots (polys i)=Ninth.scaledArchive (datum i) := by
  simpa only [test,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using checked i

variable {K : Type} [Field K]

theorem integral_eq [Algebra ℚ K] (x : ℕ→K)
    (h : ∀ i, evalR 42 x (equations i)=0) (j : Fin 11) :
    evalTerms (polys j) (fun i=>x i.val)=0 := by
  obtain ⟨s,b,_⟩ := transfer j
  rw [polys,←scaled_eval x (codes j) b,←s,evalR_scale,h,mul_zero]

theorem direction_degree (j : Fin 11) (p : Term) (hp : p∈polys j) :
    weightedNatDegree weight p.e=ε j := by
  rw [scaled_degree]
  exact of_decide_eq_true (List.all_eq_true.mp (transfer j).2.2.1 p hp)

theorem direction_scale (t : K) (v : Fin 11→K) (j : Fin 11) :
    evalTerms (polys j) (fun i=>t^(weight i)*v i)=t^(ε j)*evalTerms (polys j) v := by
  have e (p : Term) (hp : p∈polys j) :
      termEval (fun i=>t^(weight i)*v i) p=t^(ε j)*termEval v p := by
    unfold termEval
    rw [weighted_monomial_scale t weight p.e (fun i=>t^(weight i)*v i) v (fun _=>rfl),
      direction_degree j p hp]
    ring
  unfold evalTerms
  rw [List.map_congr_left e,List.sum_map_mul_left]

theorem archived_eq [CharP K 31] (x : Fin 11→K)
    (h : ∀ i, evalTerms (polys i) x=0) (i : Fin 11) :
    TransferWide.evalSPoly 11 (reordered x) (datum i)=0 := by
  obtain ⟨d,p⟩ := (transfer i).2.2.2
  rw [wide_row]
  apply Balanced.packed_archive_zero (n:=11) slots (polys i) (reordered x) (datum i) d p
  rw [point_permute,h]

theorem all_archived_eq [CharP K 31] (x : Fin 11→K)
    (h : ∀ i, evalTerms (polys i) x=0) :
    ∀ u∈archive, TransferWide.evalSPoly 11 (reordered x) (TransferWide.unpackSPoly 2502 u)=0 := by
  intro u hu
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem hu
  rw [←e]
  exact archived_eq x h ⟨j,by rwa [←count]⟩

theorem affine (finished : ∀ {K : Type} [CommRing K] [Algebra (ZMod 31) K] (x : ℕ→K),
      (∀ u∈TransferWide.Reduction.Case193.orig.take 11,
        TransferWide.evalSPoly 11 x (TransferWide.unpackSPoly 2502 u)=0) →
      x 10=0 ∧ x 9=0 ∧ x 8=0 ∧ x 7=0)
    [CharP K 31] [Algebra (ZMod 31) K] (x : Fin 11→K)
    (h : ∀ i, evalTerms (polys i) x=0) :
    x 7=0 ∧ x 8=0 ∧ x 9=0 ∧ x 10=0 := by
  obtain ⟨b,w,g,r⟩ := finished (reordered x) (all_archived_eq x h)
  exact ⟨w,b,g,r⟩

#print axioms transfer
#print axioms integral_eq
#print axioms direction_degree
#print axioms direction_scale
#print axioms archived_eq
#print axioms all_archived_eq
#print axioms affine

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
