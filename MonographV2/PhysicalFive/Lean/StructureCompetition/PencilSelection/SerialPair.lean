module

public import StructureCompetition.PencilSelection.SixPair

/-!
# Dependence of gate six on the fifth product

PAIR-OBSTRUCTION.md §1. The only effective serial case is a
twenty multiplied by a quartic. That quartic is drawn from the
second space and may include either low input independently.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg}

theorem FastFour.quartic (S : FastFour V) {f : ℝ[X]} (hf : f ∈ V)
    (hd : f.natDegree = 4) : S.L.height = 4 ∧ f ∈ S.second := by
  have ht := S.pattern
  have hu := (S.T.drop hf).resolve_right (by omega)
  have he := (S.H.drop hu).resolve_right (by omega)
  have hk := S.L.degrees he
  exact ⟨by omega,he⟩

def SixPair.serial (A : SixPair V) : Prop :=
  A.fifth.natDegree = 20 ∧ A.sixth.natDegree = 24 ∧ A.prefixData.L.height = 4 ∧
  ((A.sixthLeft.natDegree = 20 ∧ A.sixthRight.natDegree = 4 ∧
      A.sixthRight ∈ A.prefixData.second) ∨
    (A.sixthRight.natDegree = 20 ∧ A.sixthLeft.natDegree = 4 ∧
      A.sixthLeft ∈ A.prefixData.second))

def SixPair.direct (A : SixPair V) : Prop := A.sixthLeft ∈ V ∧ A.sixthRight ∈ V

theorem SixPair.dependence (A : SixPair V) : A.direct ∨ A.serial := by
  have h₁ : A.fifth.natDegree = 20 ∨ A.fifth.natDegree = 24 :=
    A.fifth_shape.imp And.left And.left
  have h₂ := A.sums.2
  have h₃ := A.high.2.2
  have h₄ : A.sixth.natDegree ≤ 24 := A.cap6
  have h₅ := A.positive
  rcases A.member A.c with hc|hc
  · rcases A.member A.d with hd|hd
    · exact Or.inl ⟨hc,hd⟩
    have he : A.sixthLeft.natDegree = 4 := by omega
    obtain ⟨hx,hy⟩ := A.prefixData.quartic hc he
    exact Or.inr ⟨by omega,by omega,hx,Or.inr ⟨by omega,he,hy⟩⟩
  have he : A.sixthRight.natDegree = 4 := by omega
  have hd := (A.member A.d).resolve_right (by omega)
  obtain ⟨hx,hy⟩ := A.prefixData.quartic hd he
  exact Or.inr ⟨by omega,by omega,hx,Or.inl ⟨by omega,he,hy⟩⟩

theorem SixPair.direct_shape {A : SixPair V} (h : A.direct) :
    (A.sixth.natDegree = 20 ∧ A.prefixData.twenty A.sixthLeft.natDegree A.sixthRight.natDegree) ∨
    (A.sixth.natDegree = 24 ∧
      A.prefixData.twentyFour A.sixthLeft.natDegree A.sixthRight.natDegree) :=
  A.prefixData.product h.1 h.2 A.high.2.1 A.cap6

theorem SixPair.cases (A : SixPair V) :
    A.serial ∨ (A.direct ∧ ((A.fifth.natDegree = 20 ∧ A.sixth.natDegree = 24) ∨
      (A.fifth.natDegree = 24 ∧ A.sixth.natDegree = 20) ∨
      (A.fifth.natDegree = 24 ∧ A.sixth.natDegree = 24))) := by
  rcases A.dependence with hi|hs
  · have h₁ : A.fifth.natDegree = 20 ∨ A.fifth.natDegree = 24 :=
      A.fifth_shape.imp And.left And.left
    have h₂ : A.sixth.natDegree = 20 ∨ A.sixth.natDegree = 24 :=
      (A.direct_shape hi).imp And.left And.left
    have h₃ := A.high.2.2
    exact Or.inr ⟨hi,by omega⟩
  exact Or.inl hs

end
end StructureCompetition.PencilSelection
