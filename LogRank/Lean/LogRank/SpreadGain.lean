module

public import LogRank.SpreadRandom

/-! Entropy growth of a column law under an independent binary sum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {T : I → Y → Y} {ρ : Law I} {μ : Law Y}

variable [AddCommGroup G]

def difference (T : I → Y → Y) (w : Y → G) (i : I) (y : Y) := w y + w (T i y)

theorem entropy_gain (ht : Resets ρ μ T) (w : Y → G) :
    R (law μ w) (law μ w) ≤ 2 * E ρ (fun i => info μ (difference T w i)) := by
  let m := pair ρ μ
  let U (z : I × Y) := w z.2
  let V (z : I × Y) := w (T z.1 z.2)
  let Z (z : I × Y) := U z + V z
  have h := submodular m Z Prod.fst U
  have h₁ : joint m Prod.fst U = H ρ + H (law μ w) := by
    have e := info_pair ρ μ (fun i => i) w
    rw [info_id] at e
    exact e
  have h₂ : joint m Prod.fst U ≤ joint m Z (fun a => (a.1,U a)) := by
    apply info_mono
    exact fun _ _ e => congrArg Prod.snd e
  have h₃ : joint m Z U = 2 * H (law μ w) := by
    have e : joint m Z U = joint m U V := by
      apply info_same
      intro a b
      simp only [Z,Prod.mk.injEq]
      constructor
      · rintro ⟨e,k⟩
        rw [k] at e
        exact ⟨k,add_left_cancel e⟩
      exact fun e => ⟨congrArg₂ (·+·) e.1 e.2,e.1⟩
    rw [e,joint,info,show law m (fun a => (U a,V a)) = _ from
      matches_pair ht (u := w) (v := w),H_pair,two_mul]
  have h₄ : info m Z = H (plus (law μ w) (law μ w)) := by
    have e := matches_pair ht (u := w) (v := w)
    rw [plus,← e,law_comp]
    rfl
  have h₅ : joint m Z Prod.fst - H ρ = E ρ (fun i => info μ (difference T w i)) := by
    rw [joint_comm]
    have he : info m Prod.fst = H ρ := congrArg H (law_fst ρ (fun _ => μ))
    rw [← he]
    exact given_draw ρ μ (difference T w)
  rw [R]
  linarith only [h,h₁,h₂,h₃,h₄,h₅]

end LogRank.Spread
