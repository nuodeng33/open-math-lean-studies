module

public import MAISO2Phase

@[expose] public section

/-! T3, large-regret regime: exact equality at budget zero, hence also
at all larger budgets. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology ENat
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

def mid : Theta := θ 0 (by norm_num)

def sampleCount (B ε δ ζ : ℝ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ n : ℕ, R (experiment (interval B) guess δ) ζ n ≤ ε ∧ m = n}

theorem phase_large (hb : 0 < B) (hu : B < 1) (hd : B/2 ≤ δ)
    {ζ : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) :
    F (interval B) guess δ = B/2 ∧
    (∀ n, R (experiment (interval B) guess δ) ζ n = B/2) ∧
    sampleCount B (F (interval B) guess δ) δ ζ = 0 := by
  have hd' : 0 ≤ δ := by linarith
  have hf : F (interval B) guess δ = B/2 := by
    rw [floor_eq hb hu.le hd',width_large hb hd]; ring
  have hr (n : ℕ) : R (experiment (interval B) guess δ) ζ n = B/2 := by
    apply le_antisymm
    · let a : Report ScalarRows := ((),fun _ => mid)
      let μ : Randomized ScalarRows := ⟨Measure.dirac a,inferInstance⟩
      refine csInf_le (ceil_bdd (possible (interval_active hb.le) guess hd') hz n)
        ⟨_,Plan.stop n μ,?_⟩
      rintro π ⟨⟩ x hx
      have hc : coord x ∈ Icc (-B) B := hx.1
      simp only [E,μ,a,integral_dirac,cost,if_true]
      rw [dist_coord,mid,coord_θ,sub_zero]
      exact div_le_div_of_nonneg_right (abs_le.mpr hc) (by norm_num)
    · rw [←hf]
      exact (guess_limit hb.le hd').2 ζ hz |>.1 n
  refine ⟨hf,hr,le_antisymm ?_ bot_le⟩
  unfold sampleCount
  exact sInf_le ⟨0,(hr 0).trans_le hf.symm.le,by simp⟩

#print axioms phase_large

end
end MAIS.O2.Scalar
