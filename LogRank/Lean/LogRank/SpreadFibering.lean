module

public import LogRank.SpreadTrial

/-! The addition-fiber identity of Gowers, Green, Manners and Tao, with a variational lower bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


variable [AddCommGroup G]

def edge (a b : Law G) := post (pair a b) (fun z => z.1+z.2) Prod.fst

theorem edge_mix (a b : Law G) : mix (plus a b) (edge a b) = a := by
  rw [edge,plus,post_mix]
  exact law_fst _ _

theorem edge_given (a b : Law G) :
    given (pair a b) Prod.fst (fun z => z.1+z.2) = H a + H b - H (plus a b) := by
  rw [given,joint_sum,add_info]

theorem edge_entropy (a b : Law G) : E (plus a b) (fun x => H (edge a b x)) =
    H a + H b - H (plus a b) := by
  rw [edge,plus,post_entropy,edge_given]
  rfl

def expense (a b c d : Law G) :=
  E (pair (plus a b) (plus c d)) (fun z => R (edge a b z.1) (edge c d z.2))

theorem fibers (a b c d : Law G) :
    R a c + R b d = R (plus a b) (plus c d) + expense a b c d + 2 * gap a b c d := by
  have he : expense a b c d =
      2 * given (trial a b c d) across halves -
        (H a + H b - H (plus a b)) - (H c + H d - H (plus c d)) := by
    have h := cond_R (pair a b) (pair c d) (fun z => z.1+z.2) (fun z => z.1+z.2)
      Prod.fst Prod.fst
    rw [edge_given,edge_given] at h
    exact h
  rw [he,gap]
  simp only [given,total_cross,info,whole_law]
  unfold R
  ring

theorem Stable.fibers_bound {p q : Law G} (hs : Stable p q) (a b c d : Law G) :
    512 * (R p q + R (plus a b) (plus c d) + 2 * gap a b c d - R a c - R b d) ≤
      R a p + R c q + (H (plus a b) - H b) + (H (plus c d) - H d) := by
  have h := hs.avg (pair (plus a b) (plus c d))
    (fun z => edge a b z.1) (fun z => edge c d z.2)
  rw [mix_left,mix_right,edge_mix,edge_mix] at h
  have e₁ : E (pair (plus a b) (plus c d)) (fun z => H (edge a b z.1)) =
      H a + H b - H (plus a b) := by rw [E_pair];simp only [E_const,edge_entropy]
  have e₂ : E (pair (plus a b) (plus c d)) (fun z => H (edge c d z.2)) =
      H c + H d - H (plus c d) := by simp only [E_pair,E_const,edge_entropy]
  rw [e₁,e₂] at h
  have e := fibers a b c d
  unfold expense at e
  linarith only [h,e]

end LogRank.Spread
