import SecondPoleLinkPeakDirectionRScalar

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

theorem Chart.comparable [CharP (ResidueField V.valuationSubring) 31]
    (p : Chart V A L z 0 (some 1) 3) (hd : picture V z 0=0)
    (hf : picture V z 2=0) (hs : picture V z 5=0) :
    ComparableR V z := by
  let R := V.valuationSubring
  let r := residue R
  let o := clearVec 0 0 z
  have bd (i : Fin 11) : V (o i)≤1 := by
    fin_cases i
    · exact p.bound 0 (by decide) (by decide)
    · exact p.bound 1 (by decide) (by decide)
    · exact p.bound 2 (by decide) (by decide)
    · exact p.bound 3 (by decide) (by decide)
    · change V (0*z 4)≤1
      rw [zero_mul,map_zero];exact zero_le
    · exact p.bound 5 (by decide) (by decide)
    · change V (0*z 6)≤1
      rw [zero_mul,map_zero];exact zero_le
    · exact p.bound 7 (by decide) (by decide)
    · exact p.bound 8 (by decide) (by decide)
    · exact p.bound 9 (by decide) (by decide)
    exact p.bound 10 (by decide) (by decide)
  let t : Fin 11→R := fun i=>⟨o i,bd i⟩
  let l : R := ⟨L,p.tp.1.le⟩
  have ll : r l=0 := (ground_lift V l).symm.trans (ground_small V p.tp.1)
  have get (i : Fin 11) (h : o i=z i) : r (t i)=ground V (z i) :=
    (ground_lift V (t i)).symm.trans (congrArg (ground V) h)
  have gx : ground V (z 1)=1 := by rw [show z 1=1 from p.tp.2.one,ground_one]
  have gr : ground V (z 10)=1 := by rw [show z 10=1 from p.od.one,ground_one]
  have one (d : R) (nz : r d≠0) : V (R.subtype d)=1 := by
    refine le_antisymm d.property (le_of_not_gt fun sm=>nz ?_)
    exact (ground_lift V d).symm.trans (ground_small V sm)
  have eq (j : Fin 11) : liftRow 1 L z j=0 :=
    (congrArg (fun a=>liftRow a L z j) (show A=1 from p.md.one)).symm.trans (p.eq j)
  exact compare_ring (V:=V) (z:=z) (L:=L) r R.subtype (fun d=>d.property) one t l ll rfl rfl
    ((get 0 rfl).trans ((picture_at (V:=V) z 0 (by decide) (by decide)).symm.trans hd))
    ((get 1 rfl).trans gx)
    ((get 2 rfl).trans ((picture_at (V:=V) z 2 (by decide) (by decide)).symm.trans hf))
    ((get 5 rfl).trans ((picture_at (V:=V) z 5 (by decide) (by decide)).symm.trans hs))
    ((get 7 rfl).trans (ground_small V (p.od.prior 0 (by decide))))
    ((get 8 rfl).trans (ground_small V (p.od.prior 1 (by decide))))
    ((get 9 rfl).trans (ground_small V (p.od.prior 2 (by decide))))
    ((get 10 rfl).trans gr) eq

#print axioms Chart.comparable

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31

