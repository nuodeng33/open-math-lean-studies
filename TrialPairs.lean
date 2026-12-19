module

public import TrialStats
public import TrialPlane

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Trials
variable {q : ℕ} {T : Design m q} {V U C : Dict (Ambient n) m}

def r : ℝ := Real.sqrt ((2 : ℕ) : ℝ)
theorem r_sqrt_arg_nonnegative : 0 ≤ ((2 : ℕ) : ℝ) := by positivity
theorem r2 : r^2 = 2 := Real.sq_sqrt r_sqrt_arg_nonnegative
theorem rlo : 7/5 < r := by
  have h₀ : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [r2]
theorem rhi : r < 3/2 := by nlinarith [r2]
theorem rp : 0 < r := by linarith [rlo]
theorem rr : r*r = 2 := by linarith [r2]

namespace Antipodes
def innerPair : Design 4 2 where
  a := 1/10000
  b := 9996/20000
  apos := by norm_num
  bpos := by norm_num
  total := by norm_num
  L := ![0,2]
  R := ![1,3]
  ne := by decide

def crossPair : Design 4 2 := { innerPair with L := ![0,1], R := ![2,3], ne := by decide }

theorem same :
    (∀ i, p innerPair i = p crossPair i ∧ soloRate innerPair i = soloRate crossPair i) ∧
    ∃ c, IsGreatest {c | ∃ i j : Fin 4, i ≠ j ∧ cond innerPair i j = c} c ∧
         IsGreatest {c | ∃ i j : Fin 4, i ≠ j ∧ cond crossPair i j = c} c := by
  apply summary (S:=crossPair) innerPair rfl rfl
  all_goals norm_num [Matched,extra,Fin.sum_univ_two,supp,innerPair,crossPair,
    Fin.forall_fin_succ] <;> simp +decide <;> norm_num

end Antipodes

namespace Planes
def innerPair : Design 6 2 where
  a := 1/10000
  b := 9994/20000
  apos := by norm_num
  bpos := by norm_num
  total := by norm_num
  L := ![0,2]
  R := ![1,3]
  ne := by decide

def crossPair : Design 6 2 := { innerPair with L := ![0,1], R := ![2,3], ne := by decide }

theorem same :
    (∀ i, p innerPair i = p crossPair i ∧ soloRate innerPair i = soloRate crossPair i) ∧
    ∃ c, IsGreatest {c | ∃ i j : Fin 6, i ≠ j ∧ cond innerPair i j = c} c ∧
         IsGreatest {c | ∃ i j : Fin 6, i ≠ j ∧ cond crossPair i j = c} c := by
  apply summary (S:=crossPair) innerPair rfl rfl
  all_goals norm_num [Matched,extra,Fin.sum_univ_two,supp,innerPair,crossPair,
    Fin.forall_fin_succ] <;> simp +decide <;> norm_num

end Planes


end Trials
end Dictionary
