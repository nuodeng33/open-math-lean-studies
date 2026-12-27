module

public import LogRank.RelaxationPrice

/-!
Take the supremum only after fixing the linear objective,
so that the dimension can grow during the clipping step.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

open LogRank.Positive Finset

variable {X Y : Type} {Z w : X → Y → ℝ} {B : ℝ}

theorem rounded (h : Feasible Z) (hB : 0 ≤ B) (hw : ∀ S T, box w S T ≤ B)
    (S : Finset X) (T : Finset Y) :
    score w Z S T ≤ 128*(4*B-box w S T) := by
  let C := sSup (objectives w S T)
  have hh : C ≤ 64*(4*B-box w S T) + C/2 := by
    apply csSup_le (test_exists w S T)
    rintro _ ⟨G,hg,rfl⟩
    unfold C
    linarith only [residual_estimate hg hB hw S T]
  have ht : score w Z S T ≤ C := test_le h
  linarith

theorem positive_cost (h : Feasible Z) : Cost (fun x y => 1+Z x y/128) 4 := by
  intro w B hB hw S T
  have hh := rounded h hB hw S T
  have he : ((fun x y => 1+Z x y/128)*w) =
      w+(fun x y => (1/128:ℝ)*(Z*w) x y) := by
    funext x y
    simp only [Pi.add_apply,Pi.mul_apply]
    ring
  rw [he,box_add,Coupling.box_scale]
  unfold SignTest.score at hh
  linarith

theorem negative_cost (h : Feasible Z) : Cost (fun x y => 1-Z x y/128) 4 := by
  simpa only [Pi.neg_apply,neg_div,sub_eq_add_neg] using positive_cost h.neg

end LogRank.SignTest
