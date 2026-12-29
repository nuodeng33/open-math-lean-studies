module

public import RankCompetition.NR01.SkewMean

/-!
Recover the two real output coordinates on the span of the centered vertices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Real
open RankCompetition.NR01.Odd.Gon
open scoped Classical
namespace RankCompetition.NR01.Skew

namespace Balanced

variable {n r : ℕ} [NeZero n] (p : Balanced n r)

def columns : Vec r →ₗ[ℝ] (Fin n → ℝ) where
  toFun z i := cos (theta n) * (p.Y i.rev ⬝ᵥ z)
  map_add' x y := by funext i; simp [dotProduct_add,mul_add]
  map_smul' a x := by funext i; simp [dotProduct_smul]; ring

def P : Vec r →ₗ[ℝ] ℂ := (point n).comp p.columns

theorem read (hn : 3 ≤ n) (j : Fin n) : p.P (p.X j) = root j := by
  have he : p.columns (p.X j) = column j := by
    funext i
    change cos (theta n) * (p.Y i.rev ⬝ᵥ p.X j) = G i j
    rw [p.prod,← slack_form hn,rev_entry]
  rw [P,LinearMap.comp_apply,he,point_column hn]

theorem mean_zero (hn : 3 ≤ n) : p.P p.m = 0 := by
  have e := congrArg p.P p.sumX
  rw [map_sum,map_smul] at e
  simp_rw [p.read hn] at e
  rw [Transfer.Feedback.root_sum hn] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (by positivity)

omit [NeZero n] in
def W := Submodule.span ℝ (Set.range fun j => p.X j - p.m)

omit [NeZero n] in
lemma mem (j : Fin n) : p.X j - p.m ∈ p.W := Submodule.subset_span ⟨j,rfl⟩

omit [NeZero n] in
lemma orth (hn : 3 ≤ n) (z : Vec r) (hz : z ∈ p.W) : p.m ⬝ᵥ z = 0 := by
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    rw [dotProduct_sub,p.right hn,p.diag hn,sub_self]
  | zero => exact dotProduct_zero _
  | add _ _ _ _ a b => rw [dotProduct_add,a,b,add_zero]
  | smul _ _ _ a => rw [dotProduct_smul,a,smul_zero]

lemma transfer (hn : 3 ≤ n) (i : Fin n) (z : Vec r) (hz : z ∈ p.W) :
    (p.Y i - p.m) ⬝ᵥ z = - form (tan (theta n)) (root i) (p.P z) := by
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    rw [map_sub,p.mean_zero hn,sub_zero,p.read hn,p.centered hn]
  | zero => simp [form]
  | add _ _ _ _ a b => rw [dotProduct_add,map_add,form_right_add,a,b]; ring
  | smul _ _ _ a => rw [dotProduct_smul,map_smul,form_right_smul,a,smul_eq_mul]; ring

end Balanced

end RankCompetition.NR01.Skew
