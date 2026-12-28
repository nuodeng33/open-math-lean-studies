module

public import LogRank.SpreadGap
public import LogRank.SpreadBSG

/-! Three pair sums have the same conditional entropy over the total sum in characteristic two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


variable [AddCommGroup G]

omit [AddCommGroup G] in
theorem trial_swap (a : Law G) :
    law (trial a a a a) (fun z => ((z.1.2,z.1.1),z.2)) = trial a a a a := by
  apply law_ext
  intro f
  simp only [E_law,trial,E_pair]
  rw [E_swap]

def side (a : Law G) := H (plus a a) + H (plus a a) - H (plus (plus a a) (plus a a))

theorem first_side (a : Law G) : given (trial a a a a) firstSum whole = side a := by
  rw [given,whole_first,info,whole_law,side]

theorem across_side (a : Law G) : given (trial a a a a) across whole = side a := by
  rw [given,total_cross,info,whole_law,side]

theorem diagonal_side (ht : Binary G) (a : Law G) :
    given (trial a a a a) (fun z => firstSum z + across z) whole = side a := by
  have he : joint (trial a a a a) whole (fun z => firstSum z + across z)
      = joint (trial a a a a) whole across := by
    have h := congrArg (fun p => joint p whole across) (trial_swap a)
    change joint (law _ _) _ _ = _ at h
    unfold joint info at h
    rw [law_comp] at h
    have hh (z : Four G) :
        (whole ((z.1.2,z.1.1),z.2),across ((z.1.2,z.1.1),z.2)) =
        (whole z,firstSum z + across z) := by
      simp only [whole,firstSum,lastSum,across,cancel_cross ht,add_comm z.1.2 z.1.1]
    simp_rw [hh] at h
    exact h
  rw [given,he]
  exact across_side a

theorem pair_side (a : Law G) :
    given (trial a a a a) (fun z => (firstSum z,across z)) whole =
      2 * side a - gap a a a a := by
  let m := trial a a a a
  have he : joint m whole (fun z => (firstSum z,across z)) =
      joint m halves across := by
    apply info_same
    intro x y
    simp only [halves,whole,Prod.mk.injEq]
    constructor
    · rintro ⟨h,j,k⟩
      rw [j] at h
      exact ⟨⟨j,add_left_cancel h⟩,k⟩
    rintro ⟨⟨i,j⟩,k⟩
    exact ⟨congrArg₂ (·+·) i j,i,k⟩
  have hs : info m halves = joint m whole firstSum := by
    apply info_same
    intro x y
    simp only [halves,whole,Prod.mk.injEq]
    constructor
    · exact fun h => ⟨congrArg₂ (·+·) h.1 h.2,h.1⟩
    rintro ⟨h,j⟩
    rw [j] at h
    exact ⟨j,add_left_cancel h⟩
  have h₁ : given m firstSum whole = side a := first_side a
  have h₂ : given m across whole = side a := across_side a
  change given m _ _ = 2 * side a - (given m across whole - given m across halves)
  unfold given at h₁ h₂ ⊢
  linarith only [h₁,h₂,he,hs]

end LogRank.Spread
