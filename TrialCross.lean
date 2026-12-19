module

public import TrialAxes

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Trials
variable {q : ℕ} {T : Design m q} {V U C : Dict (Ambient n) m}

namespace Antipodes
def target : Dict (Ambient 2) 2 := ![w,nw]

theorem joint_eq : ∀ i, joint crossPair A i = r • (target i:Ambient 2) := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  constructor
  · change (xray:Ambient 2)+(yray:Ambient 2)=r • (w:Ambient 2)
    ext j
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> norm_num [xray,yray,w] <;> nlinarith [r2]
  change (nx:Ambient 2)+(ny:Ambient 2)=r • (nw:Ambient 2)
  ext j <;> rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
    norm_num [nx,ny,nw] <;> nlinarith [r2]

variable {W : Dict (Ambient 2) 4}
theorem near (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law crossPair A) W)
    (i : Fin 2) :
    ∃ j, Live lam (law crossPair A) W j ∧ ‖(W j:Ambient 2)-(target i:Ambient 2)‖ < 1/10 := by
  have hc (s : Fin 2) : ∃ j, (cmp j:Ambient 2) = direction (joint crossPair A s) := by
    rw [joint_eq,ray rp]
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  obtain ⟨j,hj,h⟩ := force (d:=199/200) hl hu (comparator hl hl') hc i (joint_eq i)
    rp (by norm_num) (by norm_num) (by linarith [rlo])
    (by norm_num [innerPair,crossPair]
        nlinarith [mul_le_mul_of_nonneg_left hl' hl.le,mul_lt_mul_of_pos_left rlo hl])
  exact ⟨j,hj,proximity h (by norm_num) (by norm_num)⟩

theorem forced_merge (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law crossPair A) W) :
    LiveMerge lam (law crossPair A) A W 0 (1/10) ∧ ¬ Recovers A W (1/10) := by
  obtain ⟨j,hj,hn⟩ := near hl hl' hu 0
  change ‖(W j:Ambient 2)-(w:Ambient 2)‖ < 1/10 at hn
  have hm (i) : ⟪(W j:Ambient 2),(A i:Ambient 2)⟫ < 1-1/10 := by
    apply misses hn
    revert i
    norm_num [A,xray,nx,yray,ny,w,dot,Fin.forall_fin_succ]
    all_goals repeat' first | constructor | linarith [rhi,rlo]
  refine ⟨⟨j,hj,0,2,by decide,?_⟩,excludes j hm⟩
  have hx := abs_lt.mp (coordinates hn 0)
  have hy := abs_lt.mp (coordinates hn 1)
  simp [w] at hx hy
  apply merge_of_exact
    (a:=(W j:Ambient 2) 0) (b:=(W j:Ambient 2) 1)
    le_rfl (by linarith [rlo]) (by linarith [rlo]) _ (hm 0).le (hm 2).le
  rw [show A 0 = xray by rfl, show A 2 = yray by rfl]
  ext i
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp [xray,yray]

#print axioms same
#print axioms no_merge
#print axioms forced_merge
end Antipodes
end Trials
end Dictionary
