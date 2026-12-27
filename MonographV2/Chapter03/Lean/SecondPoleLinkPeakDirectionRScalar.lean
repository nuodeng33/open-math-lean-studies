import SecondPoleLinkPeakDirectionRResidue

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 230000
set_option maxRecDepth 2400

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


open MultiplicationBudget.BReflection.Balanced (ground_one ground_iff hasPole)

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {A L : K} {z : Fin 11→K}

theorem mapR_clear (L : K) (z : Fin 11→K) :
    let o := clearVec 0 0 z
    detOne 1 L o=detOne 1 L z ∧ detTwo 1 L o=detTwo 1 L z ∧
    denomR L o=denomR L z ∧ numW L o=numW L z ∧ numB L o=numB L z := by
  have c0 : clearVec 0 0 z 0=z 0 := rfl
  have c1 : clearVec 0 0 z 1=z 1 := rfl
  have c2 : clearVec 0 0 z 2=z 2 := rfl
  have c5 : clearVec 0 0 z 5=z 5 := rfl
  have c7 : clearVec 0 0 z 7=z 7 := rfl
  have c8 : clearVec 0 0 z 8=z 8 := rfl
  have c9 : clearVec 0 0 z 9=z 9 := rfl
  have c10 : clearVec 0 0 z 10=z 10 := rfl
  simp only [detOne,detTwo,denomR,numW,numB,restR,detThree,leadW,leadB,slopeB,
    c0,c1,c2,c5,c7,c8,c9,c10,and_self]

#print axioms mapR_clear

theorem compare_ring {R F : Type} [CommRing R] [Field F] [CharP F 31]
    (φ : R →+* F) (ψ : R →+* K)
    (bounded : ∀ d, V (ψ d)≤1) (unit : ∀ d,φ d≠0 → V (ψ d)=1)
    (t : Fin 11→R) (l : R) (zero : φ l=0)
    (ht : ψ ∘ t=clearVec 0 0 z) (hl : ψ l=L)
    (h0 : φ (t 0)=0) (h1 : φ (t 1)=1) (h2 : φ (t 2)=0) (h5 : φ (t 5)=0)
    (h7 : φ (t 7)=0) (h8 : φ (t 8)=0) (h9 : φ (t 9)=0) (h10 : φ (t 10)=1)
    (eq : ∀ j,liftRow 1 L z j=0) : ComparableR V z := by
  obtain ⟨a,b,c⟩ := rat_units (φ ∘ t) h0 h1 h2 h5 h7 h8 h9 h10
  obtain ⟨u,_,v,w,_⟩ := mapR φ l t
  rw [zero] at u v w
  have qa := unit (detOne 1 l t) (fun he=>a (u.symm.trans he))
  have qb := unit (denomR l t) (fun he=>b (v.symm.trans he))
  have qc := unit (numW l t) (fun he=>c (w.symm.trans he))
  obtain ⟨pa,pb,pc,pd,pe⟩ := mapR ψ l t
  obtain ⟨da,db,dc,dd,de⟩ := mapR_clear L z
  rw [hl,ht] at pa pb pc pd pe
  refine comparison V L z eq ?_ ?_ ?_ ?_ ?_
  · exact (congrArg V (pa.trans da).symm).trans qa
  · exact (congrArg V (pc.trans dc).symm).trans qb
  · exact (congrArg V (pd.trans dd).symm).trans qc
  · exact (congrArg V (pe.trans de).symm).trans_le (bounded _)
  exact (congrArg V (pb.trans db).symm).trans_le (bounded _)

#print axioms compare_ring

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
