module

public import StructureCompetition.PencilSelection.BasisRecovery

/-!
# Exact reconstruction for both actual weak and competing spaces

PAIR-OBSTRUCTION.md §4, (7a). Adding either old readout or a
multiple of the lower output to the upper one preserves the recovered
space. All statements here allow zero octic residue.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G f g v w : ℝ[X]} {V : Reg}

theorem recovered_weak (hs : StandardPair F G)
    (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V) :
    recoveredSpace F G = P.V := by
  obtain ⟨H,T,hr,he⟩ := P.reduced
  rw [he] at hf hg
  obtain ⟨h₁,h₂⟩ := hr.recover hs hf hg
  rw [recoveredSpace,h₁,h₂,he]

theorem recovered_shift (hs : StandardPair F G)
    (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (hv : v ∈ P.V) (hw : w ∈ P.V) (b : ℝ) :
    recoveredSpace (F+C b*G+v) (G+w) = P.V := by
  have hm : (C b*G+v).natDegree ≤ 20 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hs.deg2.le)
      ((bounded_V _ _ hv).trans (by decide)))
  have h₁ := hm.trans_lt (show 20 < F.natDegree by rw [hs.deg1]; decide)
  have h₂ := (bounded_V _ _ hw).trans_lt (show 12 < G.natDegree by rw [hs.deg2]; decide)
  rw [add_assoc]
  exact recovered_weak ⟨hs.first.add_of_left (degree_lt_degree h₁),
    (natDegree_add_eq_left_of_natDegree_lt h₁).trans hs.deg1,
    hs.second.add_of_left (degree_lt_degree h₂),
    (natDegree_add_eq_left_of_natDegree_lt h₂).trans hs.deg2⟩
    ((P.V*P.V).add_mem hf ((P.V*P.V).add_mem (mul_C_mem _ hg) (V_le_V_square P hv)))
    ((P.V*P.V).add_mem hg (V_le_V_square P hw))

theorem SixPair.recovery {A : SixPair V} (ht : A.prefixData.T.height = 12) (hd : A.direct)
    (hf : f ∈ A.output) (hg : g ∈ A.output)
    (hs : StandardPair f g) (hc : f.coeff 23 = 0) : recoveredSpace f g = V := by
  obtain ⟨H,T,hr,he,h₁,h₂⟩ := A.twelve_basis ht hd hf hg hs hc
  rw [he] at h₁ h₂
  obtain ⟨ha,hb⟩ := hr.recover hs h₁ h₂
  rw [recoveredSpace,ha,hb,he]

def OrdinaryPair (f g : ℝ[X]) : Prop :=
  ∃ (V : Reg) (A : SixPair V), f ∈ A.output ∧ g ∈ A.output ∧
    A.prefixData.T.height = 12 ∧ A.direct

theorem FastFour.program (S : FastFour V) : Program initial 4 V := by
  have h₂ : Program initial 2 S.second :=
    Eq.mp (congrArg (Program initial 2) S.L.last.symm) (S.start.gate S.L.left S.L.right)
  have h₃ : Program initial 3 S.third :=
    Eq.mp (congrArg (Program initial 3) S.H.last.symm) (h₂.gate S.H.left S.H.right)
  exact Eq.mp (congrArg (Program initial 4) S.T.last.symm) (h₃.gate S.T.left S.T.right)

theorem SixPair.program (A : SixPair V) : Program initial 6 A.output :=
  (A.prefixData.program.gate A.a A.b).gate A.c A.d

theorem OrdinaryPair.joint (h : OrdinaryPair f g) (hs : StandardPair f g) (hc : f.coeff 23 = 0) :
    ∃ W, Program initial 6 W ∧ recoveredSpace f g ≤ W ∧ f ∈ W ∧ g ∈ W := by
  obtain ⟨V,A,hf,hg,ht,hd⟩ := h
  rw [A.recovery ht hd hf hg hs hc]
  exact ⟨A.output,A.program,le_sup_left.trans le_sup_left,hf,hg⟩

end
end StructureCompetition.PencilSelection
