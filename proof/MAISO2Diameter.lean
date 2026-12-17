module

public import MAISO2Adaptive

@[expose] public section

/-! Exact minimax expected loss at every integer budget in the diameter example. -/
open Set MeasureTheory
open scoped BigOperators Classical
namespace MAIS.O2.Example
noncomputable section

def risks (N : ℕ) (ζ δ : ℝ) (ν : Strategy) : Set ℝ :=
  Set.range fun u : World δ => expected N ζ ν u.val.2 u.val.1

def worst (N : ℕ) (ζ δ : ℝ) (ν : Strategy) := sSup (risks N ζ δ ν)

def minimax (N : ℕ) (ζ δ : ℝ) := sInf (Set.range (worst N ζ δ))

theorem all_lower {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) (N : ℕ) (ν : Strategy) :
    1/8 ≤ worst N ζ (1/8) ν := by
  have hi : BddAbove (risks N ζ (1/8) ν) := by
    refine ⟨1,?_⟩
    rintro _ ⟨u,rfl⟩
    exact (expected_unit u.property.1 hz ν u.val.2 N).2
  obtain ⟨π,hπ⟩ := commonFamily
  have hu (θ : ℝ) (ht : θ ∈ window) : expected N ζ ν π θ ≤ worst N ζ (1/8) ν :=
    le_csSup hi ⟨⟨(θ,π),ht,hπ θ ht⟩,rfl⟩
  linarith [endpoint_expected hz ν π N,hu (3/8) (by norm_num [window]),
    hu (5/8) (by norm_num [window])]

def direct : Query := ⟨![1,0,0,0],by
  constructor
  · intro j; fin_cases j <;> norm_num
  · norm_num [Fin.sum_univ_succ]⟩

theorem middleHalfMemPalomar : (1/((2 : ℕ) : ℝ)) ∈ Icc (0 : ℝ) 1 := by norm_num
def middle : Script := (fun _ => direct, fun _ => ⟨1/((2 : ℕ) : ℝ),middleHalfMemPalomar⟩)

def midpoint : Strategy := ⟨Measure.dirac middle,by infer_instance⟩

theorem middle_cost (N : ℕ) (ζ θ : ℝ) (π : Policy) :
    expected N ζ midpoint π θ = |1/2-θ| := by
  have h (n : ℕ) (t : Hist) : play ζ π (residual θ) n t middle = |1/2-θ| := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih => rw [play,ih,ih]; ring
  change (∫ a, play ζ π (residual θ) N [] a ∂Measure.dirac middle) = _
  rw [integral_dirac]
  exact h N []

theorem midpoint_optimal {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) (N : ℕ) :
    worst N ζ (1/8) midpoint = 1/8 := by
  apply le_antisymm _ (all_lower hz N midpoint)
  obtain ⟨π,h⟩ := commonFamily
  have ht : (3/8:ℝ) ∈ window := by norm_num [window]
  have u : World (1/8) := ⟨(3/8,π),ht,h _ ht⟩
  apply csSup_le (show (risks N ζ (1/8) midpoint).Nonempty from ⟨_,u,rfl⟩)
  rintro _ ⟨v,rfl⟩
  change expected N ζ midpoint v.val.2 v.val.1 ≤ 1/8
  rw [middle_cost]
  exact scalar_example_gap.1 _ v.property.1

theorem risk_exact {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) (N : ℕ) :
    minimax N ζ (1/8) = 1/8 := by
  unfold minimax
  apply IsLeast.csInf_eq
  refine ⟨⟨midpoint,midpoint_optimal hz N⟩,?_⟩
  rintro _ ⟨ν,rfl⟩
  exact all_lower hz N ν

theorem diameter_counterexample {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) :
    (∃ π : Policy, identified (1/8) π = window ∧
      IsGreatest (diamDistances (identified (1/8) π)) (1/4)) ∧
    (∀ N : ℕ, minimax N ζ (1/8) = 1/8) ∧
    worst 0 ζ (1/8) midpoint ≤ 3/16 ∧ (3/16:ℝ) < 1/4 :=
  ⟨identified_diameter,risk_exact hz,by rw [midpoint_optimal hz]; norm_num,by norm_num⟩

#print axioms all_lower
#print axioms midpoint_optimal
#print axioms diameter_counterexample

end
end MAIS.O2.Example
