module

public import TrialPlanes

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Trials
variable {q : ℕ} {T : Design m q} {V U C : Dict (Ambient n) m}

namespace Planes
variable {W : Dict (Ambient 4) 6}

theorem comparator (hl : 0 < lam) (hl' : lam ≤ 1/2) :
    (∑ i, loss lam (A i:Ambient 4) cmp) ≤ 22*lam/3 := by
  have h₁ := stores (C:=cmp) (w:=a1) hl (by linarith) 0 rfl
  have h₂ := stores (C:=cmp) (w:=a2) hl (by linarith) 1 rfl
  have h₃ := stores (C:=cmp) (w:=a3) hl (by linarith) 2 rfl
  have h₄ := stores (C:=cmp) (w:=a4) hl (by linarith) 3 rfl
  have h₅ : loss lam (a5:Ambient 4) cmp ≤ lam * (5/3) := by
    apply fits (z:=![(5:ℝ)/6,5/6,0,0,0,0]) hl
    · intro i
      fin_cases i <;> norm_num
    · ext j
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
        norm_num [fit,cmp,a1,a2,a5,Fin.sum_univ_succ]
    norm_num [mass,Fin.sum_univ_succ]
  have h₆ : loss lam (a6:Ambient 4) cmp ≤ lam * (5/3) := by
    apply fits (z:=![(0:ℝ),0,5/6,5/6,0,0]) hl
    · intro i
      fin_cases i <;> norm_num
    · ext j
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
        norm_num [fit,cmp,a3,a4,a6,Fin.sum_univ_succ]
    norm_num [mass,Fin.sum_univ_succ]
  simp [A,Fin.sum_univ_succ]
  linarith

theorem joint_eq (i : Fin 2) : joint crossPair A i = r • (target i:Ambient 4) := by
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · change (a1:Ambient 4) + (a3:Ambient 4) = r • (w:Ambient 4)
    ext j
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
      norm_num [a1,a3,w] <;> nlinarith [r2]
  change (a2:Ambient 4) + (a4:Ambient 4) = r • (w':Ambient 4)
  ext j
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [a2,a4,w'] <;> nlinarith [r2]

theorem near (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law crossPair A) W)
    (i : Fin 2) :
    ∃ j, Live lam (law crossPair A) W j ∧ ‖(W j:Ambient 4)-(target i:Ambient 4)‖ < 3/20 := by
  have hc (s : Fin 2) : ∃ j, (cmp j:Ambient 4) = direction (joint crossPair A s) := by
    rw [joint_eq,ray rp]
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact ⟨4,rfl⟩
    exact ⟨5,rfl⟩
  obtain ⟨j,hj,h⟩ := force (d:=99/100) hl hu (comparator hl hl') hc i (joint_eq i)
    rp (by norm_num) (by norm_num) (by linarith [rlo])
    (by norm_num [innerPair,crossPair]
        nlinarith [mul_le_mul_of_nonneg_left hl' hl.le,mul_lt_mul_of_pos_left rlo hl])
  exact ⟨j,hj,proximity h (by norm_num) (by norm_num)⟩

theorem obstruct (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law crossPair A) W) :
    ¬ Recovers A W (1/10) := by
  obtain ⟨j,_,hn⟩ := near hl hl' hu 0
  apply excludes j
  intro i
  apply misses hn
  revert i
  norm_num [A,target,w,a1,a2,a3,a4,a5,a6,dot4,Fin.forall_fin_succ]
  all_goals repeat' first | constructor | linarith [rhi,rlo]

#print axioms exact_recovery
#print axioms same
#print axioms near
#print axioms obstruct
end Planes
end Trials
end Dictionary
