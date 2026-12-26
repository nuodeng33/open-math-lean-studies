import SixTau00FixedPointCore
import SixNormalizedJoint
open Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 500000

attribute [local irreducible] sixTauOps sixTauEnds sixTau00Rows sixTau00Centers sixTau00Braw sixTau00InputModel sixTau00Bden

def sixTauExtPart (v:Fin 38→ℝ):Fin 26→ℝ:=leftPart (m:=26) (n:=12) v
def sixTauIntPart (v:Fin 38→ℝ):Fin 12→ℝ:=rightPart (m:=26) (n:=12) v

theorem pure_affine_continuous {q:ℕ} (a:Fin q→ℝ) (c:ℝ):
    Continuous (fun v:Fin q→ℝ=>c+∑ j:Fin q,a j*v j):=by
  have hs:Continuous (fun v:Fin q→ℝ=>∑ j:Fin q,a j*v j):=
    continuous_finsetSum Finset.univ
      (f:=fun j (v:Fin q→ℝ)=>a j*v j) fun j _=>
        (continuous_const : Continuous (fun _ :Fin q→ℝ=>a j)).mul
          (continuous_apply j : Continuous (fun v:Fin q→ℝ=>v j))
  exact continuous_const.add hs

theorem sixTau00Input_continuous_full (i:ℕ):
    Continuous (fun v:Fin 38→ℝ=>sixTau00InputReal v i):=by
  by_cases hi:i<38
  · simp only [sixTau00InputReal,dite_eq_left hi]
    let m:=sixTau00InputModel ⟨i,hi⟩
    have he:=pure_affine_continuous m.a m.c
    simpa only [TaylorModel.linear,m] using he
  · simp only [sixTau00InputReal,dite_eq_right hi]
    exact continuous_const

def sixTau00JointF (v:Fin 38→ℝ) (i:Fin 12):ℝ:=
  evalGraphReal sixTauOps (sixTau00InputReal v) (sixTauEnds.getD i.val 0)

theorem sixTau00JointF_continuous (i:Fin 12):Continuous (fun v=>sixTau00JointF v i):=by
  unfold sixTau00JointF
  exact evalGraphReal_continuous sixTauOps sixTau00InputReal
    sixTau00Input_continuous_full (sixTauEnds.getD i.val 0)

/-- Original simultaneous 38-dimensional chart theorem. The exact row
certificate and exterior calibration are the only premises; the abstract
fixed-point proof never expands the actual 720-node circuit. -/
theorem sixTau00_joint_root_from_rows (req:(Fin 38→ℝ)→Fin 26→ℝ)
    (hreqcont:Continuous req)
    (hreq:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i,|req v i|≤1)
    (hrows:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(List.range 12 |>.map (sixTau00RowTerm (evalGraphReal sixTauOps
        (sixTau00InputReal v)) i.val)).sum-sixTau00RadReal i*v (Fin.natAdd 26 i)|<sixTau00RadReal i):
    ∃ v:Fin 38→ℝ,(∀ j,|v j|≤1)∧sixTauExtPart v=req v∧
      ∀ i:Fin 12,sixTauActualResidual (sixTau00InputReal v) i=0:=by
  have hm:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(sixTau00Breal.mulVec (sixTau00JointF v)) i-sixTau00RadReal i*rightPart (m:=26) (n:=12) v i|<sixTau00RadReal i:=by
    intro v hv i
    have h:=hrows v hv i
    rw [sixTau00_row_matrix_generic] at h
    exact h
  obtain ⟨v,hv,he,hz⟩:=normalized_joint_residual_root (m:=26) (n:=12)
    sixTau00Breal sixTau00Breal_injective sixTau00RadReal sixTau00RadReal_pos
    sixTau00JointF req sixTau00JointF_continuous hreqcont hreq hm
  refine ⟨v,hv,he,?_⟩
  intro i
  have hh:=congrFun hz i
  change evalGraphReal sixTauOps (sixTau00InputReal v) (sixTauEnds.getD i.val 0)=0 at hh
  rw [←sixTauEnds_getD i] at hh
  exact (sixTauGraph_actual_residual _ _ (sixTau_realizes _) i).symm.trans hh

#print axioms sixTau00_joint_root_from_rows
end
end ChapterSixVolume
