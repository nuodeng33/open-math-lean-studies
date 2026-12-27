import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import BReflection.TransferWideSoundness
namespace MultiplicationBudget.BReflection.Kronecker
def octDirection {K : Type*} [Zero K] (x : ℕ → K) (i : ℕ) : K :=
  if hi : i < 5 then (![x 0,x 1,x 7,x 9,x 10] : Fin 5 → K) ⟨i,hi⟩ else 0
end MultiplicationBudget.BReflection.Kronecker

namespace MultiplicationBudget.BReflection.OcticRank
open MultiplicationBudget.BReflection.Kronecker
open MultiplicationBudget.BReflection.TransferWide
noncomputable section

def octDirectionIndex : Fin 5→Fin 11 := ![0,1,7,9,10]

lemma octDirection_eq {K:Type*} [Zero K] (x:ℕ→K) (i:Fin 5):
    octDirection x i.val=x (octDirectionIndex i).val:=by
  fin_cases i <;> rfl

/-- A ring-valued zero-row proof for the original ordered octic chart is
an actual membership proof for each of its five archived direction
variables, not just absence of nonzero directions over finite points.
The entire original raw ideal (including all square products) is used. -/
theorem octic_direction_mem_of_zero (origRaws:List ℕ) (uFuel:ℕ)
    (hzero:∀ {A:Type} [CommRing A], (10007:A)=0 →
      ∀ (x:ℕ→A), (∀ raw∈origRaws, evalSPoly 11 x (unpackSPoly uFuel raw)=0) →
        ∀ i:Fin 5,octDirection x i.val=0):
    ∀ i:Fin 5,(MvPolynomial.X (octDirectionIndex i):MvPolynomial (Fin 11) (ZMod 10007))∈
      Ideal.span {g | ∃ raw∈origRaws,g=spolyToMvPoly 10007 11 (unpackSPoly uFuel raw)}:=by
  let S:Set (MvPolynomial (Fin 11) (ZMod 10007)):=
    {g | ∃ raw∈origRaws,g=spolyToMvPoly 10007 11 (unpackSPoly uFuel raw)}
  let I:Ideal (MvPolynomial (Fin 11) (ZMod 10007)):=Ideal.span S
  let Q:=MvPolynomial (Fin 11) (ZMod 10007) ⧸ I
  let xQ:ℕ→Q:=fun i=>
    if hi:i<11 then Ideal.Quotient.mk I (MvPolynomial.X ⟨i,hi⟩) else 0
  have hpQ:(10007:Q)=0:=by
    change ((10007:ℕ):Q)=0
    rw [←map_natCast (algebraMap (ZMod 10007) Q),ZMod.natCast_self,map_zero]
  have hxQ:(fun i:Fin 11=>xQ i.val)=
      fun i:Fin 11=>Ideal.Quotient.mk I (MvPolynomial.X i):=by
    funext i
    simp [xQ,i.isLt]
  have haev:MvPolynomial.aeval (fun i:Fin 11=>Ideal.Quotient.mk I (MvPolynomial.X i))=
      Ideal.Quotient.mkₐ (ZMod 10007) I:=by
    ext i
    simp
  have horigQ:∀ raw∈origRaws,evalSPoly 11 xQ (unpackSPoly uFuel raw)=0:=by
    intro raw hraw
    rw [←aeval_spolyToMvPoly (p:=10007) 11 xQ,hxQ,haev]
    change Ideal.Quotient.mk I (spolyToMvPoly 10007 11 (unpackSPoly uFuel raw))=0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨raw,hraw,rfl⟩
  intro i
  have hh:=hzero hpQ xQ horigQ i
  rw [octDirection_eq] at hh
  have hq:Ideal.Quotient.mk I (MvPolynomial.X (octDirectionIndex i))=0:=by
    simpa [xQ,(octDirectionIndex i).isLt] using hh
  exact Ideal.Quotient.eq_zero_iff_mem.mp hq

#print axioms octic_direction_mem_of_zero
end
end MultiplicationBudget.BReflection.OcticRank
