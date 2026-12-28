module

public import StructureCompetition.PencilSelection.SignedRepairs

/-!
# Two genuine positions after separate cubic changes

ONE-DIRECTION.md §2. Compare the two changes in the coordinate of A.
Both grow on the negative tail. They do not produce a second
uncorrected position.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {Y : ℝ[X]} {d : ℝ}

theorem TailData.cubic_repairs (h : TailData Y d) :
    ∃ t u a b : ℝ, t < 0 ∧ 0 < u ∧ (tailScale d)^21/2^14 < a ∧
      b < -((tailScale d)^21/2^14) ∧
      mark (chosenPrefix Y d) (chosenHead Y d+C a*X^3) (chosenSecond Y d) t ∧
      mark (chosenPrefix Y d) (chosenHead Y d+C b*X^3) (chosenSecond Y d) u := by
  let z : InBox := ⟨_,Metric.ball_subset_closedBall h.box⟩
  obtain ⟨t,u,ht,hu,_,hn,_,hp,ha,hb⟩ := seed_cubic_roots z
  have hr := seed_realizes z.property
  have hh := (seed_residue z.property).ne
  have hs := tailScale_pos h.negative
  have hl := (ht.marked hh hr).scaled hs.ne'
  have hg := (hu.marked hh hr).scaled hs.ne'
  rw [dilate_add,dilate_monomial hs.ne' (by decide : 3 ≤ 24)] at hl hg
  refine ⟨_,_,_,_,mul_neg_of_pos_of_neg (pow_pos hs 4) hn,mul_pos (pow_pos hs 4) hp,?_,?_,hl,hg⟩
  · simpa only [mul_one_div] using mul_lt_mul_of_pos_left ha (pow_pos hs 21)
  simpa only [mul_neg,mul_one_div] using mul_lt_mul_of_pos_left hb (pow_pos hs 21)

theorem cubic_corrections_tail (M R : ℝ) :
    ∀ᶠ d in atBot, ∀ Y : ℝ[X], centered44 Y → ‖lowTarget Y‖ ≤ M →
      TailData Y d ∧ ∃ t u a b : ℝ, t < 0 ∧ 0 < u ∧ R < a ∧ b < -R ∧
        mark (chosenPrefix Y d) (chosenHead Y d+C a*X^3) (chosenSecond Y d) t ∧
        mark (chosenPrefix Y d) (chosenHead Y d+C b*X^3) (chosenSecond Y d) u := by
  have he : Tendsto (fun d => (tailScale d)^21/2^14) atBot atTop :=
    ((tendsto_pow_atTop (by decide : 21 ≠ 0)).comp tailScale_large).atTop_div_const (by norm_num)
  filter_upwards [he.eventually (eventually_gt_atTop R),bounded_tail M] with d hd ht
  intro Y hY hy
  have h := ht Y hY hy
  obtain ⟨t,u,a,b,h₁,h₂,h₃,h₄,h₅⟩ := h.cubic_repairs
  exact ⟨h,t,u,a,b,h₁,h₂,hd.trans h₃,h₄.trans (neg_lt_neg hd),h₅⟩

end
end StructureCompetition.PencilSelection
