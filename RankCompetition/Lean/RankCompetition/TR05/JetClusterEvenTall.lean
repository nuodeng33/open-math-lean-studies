module

public import RankCompetition.TR05.JetClusterEvenData

/-!
Split the two rows adjacent to the longer row into pairs and triples.
The first triple and the first pair share a secondary receiver.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.Even

def tall (q x y : ℕ) : Fin 9 → Batch :=
  ![⟨0,0,1,q⟩,⟨1,1,1,q⟩,⟨2,2,1,q⟩,
    ⟨3,2,3,1⟩,⟨3,1,2,x⟩,⟨3,1,3,y⟩,
    ⟨4,2,2,1⟩,⟨4,3,2,x+1⟩,⟨4,3,3,y⟩]

variable {q x y : ℕ}

def sizes (q : ℕ) : Fin 5 → ℕ := ![q,q,q,q,q+1]
def squares (q y : ℕ) : Fin 5 → ℕ := ![q,q,q,2*q+3+3*y,2*q+2+3*y]
def widths (q : ℕ) : Fin 5 → ℕ := ![0,q-3,5,q-1,0]
def shifts (x y : ℕ) : Fin 5 → ℕ := ![0,x+4*y,5,x+1+4*y,0]

theorem tall_sums (he : q = 3+2*x+3*y) (i : Fin 5) :
    fromRow (tall q x y) i Batch.n = sizes q i ∧
    fromRow (tall q x y) i (fun z => z.n ^ 2) = squares q y i ∧
    toRow (tall q x y) i Batch.n = widths q i ∧
    toRow (tall q x y) i (fun z => (z.n-1)^2) = shifts x y i := by
  fin_cases i <;>
    simp [fromRow,toRow,Fin.sum_univ_succ,tall,sizes,squares,widths,shifts] <;> omega

theorem tall_limits (hq : 7 ≤ q) (he : q = 3+2*x+3*y) (hy : y ≤ 1) (i : Fin 5) :
    sizes q i ≤ 2*q ∧ sizes q i + sizes q (prevRow i) ≤ 2*q+4 ∧
    widths q i ≤ 2*q-sizes q i ∧
    5*q+1-sizes q i + sizes q (prevRow i)^2 + shifts x y i ≤
      (2*q-sizes q i)*(2*q+4-sizes q i) + squares q y (prevRow i) := by
  have hp : (2*q-q)*(2*q+4-q) = q^2+4*q := by
    rw [show 2*q-q=q by omega,show 2*q+4-q=q+4 by omega]
    ring
  have hu : (2*q-(q+1))*(2*q+3-q)+3 = q^2+2*q := by
    rw [show 2*q-(q+1)=q-1 by omega,show 2*q+3-q=q+3 by omega]
    nlinarith only [congrArg (fun v => v*(q+3)) (show q-1+1=q by omega)]
  have ht : (q+1)^2 = q^2+2*q+1 := by ring
  fin_cases i <;> simp [prevRow,sizes,squares,widths,shifts,hp,ht] <;> omega

theorem tall_ready (hq : 7 ≤ q) (he : q = 3+2*x+3*y) (hy : y ≤ 1) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin 5) T), D.Ready (2*q) (2*q+4) (5*q+1) := by
  refine build (tall q x y) (sizes q) (squares q y) (widths q) (shifts x y)
    ?_ ?_ (tall_sums he) (tall_limits hq he hy) ?_
  · simp [Fin.sum_univ_succ,tall]
    omega
  · simp [Fin.sum_univ_succ,tall]
    omega
  intro e
  fin_cases e <;> simp [tall,sizes,nextRow,prevRow] <;> omega

end RankCompetition.TR05.Jet.Cluster.Even
