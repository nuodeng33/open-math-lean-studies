module

public import LogRank.ForkGapFiber

/-! Pointwise entropy identities for four possibly distinct laws.
The three side entropies agree only after averaging the laws. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork.Source

open scoped Classical
open LogRank.Spread
variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

def sideH (a b c d : Law G) :=
  H (plus a b) + H (plus c d) - H (plus (plus a b) (plus c d))

private theorem across_h (a b c d : Law G) :
    given (trial a b c d) across whole = sideH a c b d := by
  have he : plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := by
    rw [plus_assoc,← plus_assoc b,plus_comm b c,plus_assoc c,← plus_assoc]
  rw [given,total_cross,info,whole_law,he,sideH]

private theorem other_h (ht : Binary G) (a b c d : Law G) :
    given (trial a b c d) other whole = sideH b c a d := by
  let f : Four G → Four G := fun z => ((z.1.2,z.1.1),z.2)
  have he : Spread.law (trial a b c d) f = trial b a c d := by
    apply law_ext
    intro g
    simp only [E_law,trial,E_pair,f]
    rw [E_swap]
  have hw : (fun z => whole (f z)) = whole := by
    funext z
    simp only [f,whole,firstSum,lastSum,add_comm z.1.2 z.1.1]
  have hx : (fun z => across (f z)) = other := by
    funext z
    simp only [f,other,firstSum,across,cancel_cross ht]
  have hh := across_h b a c d
  rw [← he] at hh
  simp only [given,joint,info,law_comp] at hh ⊢
  have hw' (z) : whole (f z) = whole z := congrFun hw z
  have hx' (z) : across (f z) = other z := congrFun hx z
  simpa only [hw',hx'] using hh

private theorem together_h (p : Law (Four G)) :
    given p (fun z => (across z,other z)) whole =
       given p firstSum whole + given p across halves := by
  have hj : joint p whole (fun z => (across z,other z)) = joint p halves across := by
    apply info_same
    intro x y
    simp only [Prod.mk.injEq,other,whole,halves]
    constructor
    · rintro ⟨h,k,l⟩
      rw [k] at l
      have he := add_right_cancel l
      rw [he] at h
      exact ⟨⟨he,add_left_cancel h⟩,k⟩
    rintro ⟨⟨h,k⟩,l⟩
    rw [h,k,l]
    exact ⟨rfl,rfl,rfl⟩
  have hs : info p halves = joint p whole firstSum := by
    apply info_same
    intro x y
    simp only [halves,whole,Prod.mk.injEq]
    constructor
    · exact fun h => ⟨congrArg₂ (·+·) h.1 h.2,h.1⟩
    rintro ⟨h,k⟩
    rw [k] at h
    exact ⟨k,add_left_cancel h⟩
  simp only [given,hj,hs]
  ring

theorem split_cost (ht : Binary G) (a b c d : Law G) :
    edgeCost a b c d ≤ 6 * Spread.gap a b c d +
         4 * sideH b c a d - 2 * sideH a b c d - 2 * sideH a c b d := by
  have hv : (fun z : Four G => across z + other z) = firstSum := by
    funext z
    rw [other,add_left_comm,ht,add_zero]
  have hf : given (trial a b c d) firstSum whole = sideH a b c d := by
    rw [given,whole_first,info,whole_law,sideH]
  have hb := bsg ht (trial a b c d) whole across other
  rw [hv,together_h,across_h,other_h ht,hf] at hb
  rw [edgeCost_eq ht,Spread.gap,across_h]
  linarith only [hb]

theorem up_difference (a b c d : Law G) :
    E (pair (plus a b) (plus c d)) (fun z =>
       H (plus (edge a b z.1) (edge c d z.2))) =
       sideH a c b d - Spread.gap a b c d := by
  have hc : E (pair (plus a b) (plus c d)) (fun z =>
       H (plus (edge a b z.1) (edge c d z.2))) =
       given (trial a b c d) across halves :=
    cond_plus (pair a b) (pair c d) (fun z => z.1+z.2) (fun z => z.1+z.2)
      Prod.fst Prod.fst
  rw [hc,Spread.gap,across_h,sub_sub_cancel]

end LogRank.Fork.Source
