module

public import MAISO2Contact

@[expose] public section

/-! Explicit optimality at the transition B=1/2, δ=1/5, no flips.
The upper witness repeatedly asks only the original identity task.
The lower bound holds for all precommitted policies/adaptive plans. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


abbrev Trial := Ask (Fin 4) ScalarRows
def identityMix : tasks (Fin 4) :=
  ⟨![1,0,0,0],⟨by intro i; fin_cases i <;> simp, by simp [Fin.sum_univ_succ]⟩,
    by intro i; fin_cases i
       · exact ⟨1,by simp⟩
       · exact ⟨0,by simp⟩
       · exact ⟨0,by simp⟩
       · exact ⟨0,by simp⟩⟩
def identityQuery : Trial := ⟨(),identityMix,()⟩

theorem identity_legal {π : Policy Trial} {u : Theta} (h : legal guess δ π () u) :
    -(freqAt 0 π identityQuery * coord u) ≤ δ ∧
    (1-freqAt 0 π identityQuery) * coord u ≤ δ := by
  have he := h () identityMix
  rw [one_regret] at he
  have ha : slope identityMix.val = 1 := by simp [slope,identityMix]
  have hb : shift identityMix.val = 0 := by simp [shift,identityMix]
  rw [ha,hb,one_mul,add_zero,scalarRegret] at he
  have hc : freqAt 0 π identityQuery = responses π () identityMix () := by
    simp [freqAt,identityQuery,responses]
  rw [hc]
  constructor <;> linarith [le_max_left 0 (coord u),le_max_right 0 (coord u)]

theorem repeated (q : Trial) (ζ : ℝ) (out : ℕ → Report ScalarRows) (n : ℕ) :
    Plan Trial ScalarRows ζ n
      (fun π i u => avgCount (freqAt ζ π q) n (fun j => cost i u (out j))) := by
  induction n generalizing out with
  | zero =>
    let μ : Randomized ScalarRows := ⟨Measure.dirac (out 0),inferInstance⟩
    convert Plan.stop (Q:=Trial) (ζ:=ζ) 0 μ using 1
    funext π i u
    simp only [avgCount,E,μ,integral_dirac]
  | succ n ih => exact Plan.ask q (ih out) (ih (fun j => out (j+1)))

def report (k : ℕ) : Report ScalarRows := ((),fun _ =>
  θ (coeff k) (abs_le.mp ((coeff_bounds k).trans (by norm_num : (1:ℝ)/5 ≤ 1))))

theorem report_cost (u : Theta) (j : ℕ) : cost () u (report j) = |coord u - coeff j|/2 := by
  simp only [cost,report,if_true]
  rw [dist_coord,coord_θ]

theorem cost_bound {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) {u : Theta}
    (hu : coord u ∈ Icc (-1/2:ℝ) (1/2)) (hl : -(p*coord u) ≤ 1/5)
    (hr : (1-p)*coord u ≤ 1/5) :
    avgCount p 31 (fun k => cost () u (report k)) ≤ 5/24 := by
  rcases le_total (1/5) (coord u) with h|h
  · have he : (fun k => cost () u (report k)) = (fun k => (-1/2)*coeff k+coord u/2) := by
      funext k
      rw [report_cost,abs_of_nonneg (sub_nonneg.mpr ((abs_le.mp (coeff_bounds k)).2.trans h))]
      ring
    rw [he,avg_linear]
    change -1/2*curve p+coord u/2 ≤ _
    linarith [right_control hp hu.2 hr]
  rcases le_total (coord u) (-1/5) with hl'|hl'
  · have he : (fun k => cost () u (report k)) = (fun k => (1/2)*coeff k+(-coord u/2)) := by
      funext k
      rw [report_cost,abs_of_nonpos (sub_nonpos.mpr (show coord u ≤ coeff k from
        hl'.trans (by linarith [(abs_le.mp (coeff_bounds k)).1])))]
      ring
    rw [he,avg_linear]
    change 1/2*curve p+(-coord u/2) ≤ _
    linarith [left_control hp hu.1 hl]
  apply avg_bound hp
  intro k hk
  rw [report_cost]
  obtain ⟨he,hf⟩ := abs_le.mp (coeff_bounds k)
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [abs_le]
  constructor <;> linarith

theorem thirtyOne : R (experiment (interval (1/2)) guess (1/5)) 0 31 = 5/24 := by
  have hz : (0:ℝ) ∈ Ico (0:ℝ) (1/2) := by norm_num
  apply le_antisymm
  · refine csInf_le (ceil_bdd (possible (interval_active (by norm_num : 0 ≤ (1:ℝ)/2))
      guess (by norm_num)) hz 31) ⟨_,repeated identityQuery 0 report 31,?_⟩
    rintro π ⟨⟩ x hx
    obtain ⟨hl,hr⟩ := identity_legal hx.2
    exact cost_bound (freq_unit hz π identityQuery) (by simpa [neg_div] using
      (show coord x ∈ Icc (-(1/2):ℝ) (1/2) from hx.1)) hl hr
  · have h := (phase_limit (B:=1/2) (δ:=1/5) (by norm_num) (by norm_num)
      (by norm_num) hz).1 31
    norm_num [width,cut,lowWidth] at h
    exact h

#print axioms thirtyOne

end
end MAIS.O2.Scalar
