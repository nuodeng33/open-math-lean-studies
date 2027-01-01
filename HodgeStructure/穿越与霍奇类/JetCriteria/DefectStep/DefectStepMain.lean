import DefectStepDescend
import DefectStepFull
import DefectStepRaise

noncomputable section
namespace DefectStep.Tower

variable {T : Tower} {d : ℕ}

theorem recover (G : T.Conditions d) (V : T.Test d)
    (b : (T.stage 0).X.Bounded d) (j : ℕ) : (T.stage 0).X.Hard j :=
  Graded.all_steps b (fun k hk => at_top G V 0 k (by omega)) j

theorem full_recover (G : T.Conditions d)
    (v : ∀ i j, Range d i j → (T.stage i).Full j)
    (b : (T.stage 0).X.Bounded d) (j : ℕ) : (T.stage 0).X.Hard j :=
  recover G (fun i k h => Model.full_to_vanish (v i k h)) b j

theorem witness (G : T.Conditions d) (b : (T.stage 0).X.Bounded d)
    (j : ℕ) (bad : ¬(T.stage 0).X.Hard j) :
    ∃ i k, Range d i k ∧
      ∃ y ∈ (T.stage i).X.A (k : ℤ),
        (T.stage i).X.L y = 0 ∧
        (T.stage i).InBetti k (-y,y,0) ∧
        ¬ (T.stage i).InAlgebraic k (-y,y,0) := by
  classical
  apply Classical.byContradiction
  intro none
  apply bad
  apply recover G _ b j
  intro i k bound y hy top inB
  apply Classical.byContradiction
  intro fail
  exact none ⟨i,k,bound,y,hy,top,inB,fail⟩

end DefectStep.Tower
