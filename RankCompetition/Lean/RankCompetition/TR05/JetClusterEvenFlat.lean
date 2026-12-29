module

public import RankCompetition.TR05.JetClusterEvenData

/-!
Five equal rows. One pair in the fourth row provides the nonsingleton.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.Even

def flat (q : ℕ) : Fin 6 → Batch :=
  ![⟨0,0,1,q⟩,⟨1,1,1,q⟩,⟨2,2,1,q⟩,⟨3,3,1,q-2⟩,⟨3,0,2,1⟩,⟨4,4,1,q⟩]

theorem flat_ready {q : ℕ} (hq : 3 ≤ q) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin 5) T), D.Ready (2*q) (2*q+4) (5*q) := by
  refine build (flat q) (fun _ => q) ![q,q,q,q+2,q] ![2,0,0,0,0] ![1,0,0,0,0]
    ?_ ?_ ?_ ?_ ?_
  · simp [Fin.sum_univ_succ,flat]
    omega
  · simp [Fin.sum_univ_succ,flat]
    omega
  · intro i
    fin_cases i <;> simp [fromRow,toRow,Fin.sum_univ_succ,flat]
    omega
  · have hp : (2*q-q)*(2*q+4-q) = q^2+4*q := by
      rw [show 2*q-q=q by omega,show 2*q+4-q=q+4 by omega]
      ring
    intro i
    fin_cases i <;> simp [prevRow,hp] <;> omega
  intro e
  fin_cases e <;> simp [flat,nextRow] <;> omega

end RankCompetition.TR05.Jet.Cluster.Even
