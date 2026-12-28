module

public import LogRank.SpreadProtocol

/-! Pairwise independent endpoints obtained from a random map. -/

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

/-- The law of the other endpoint is the same from every starting point,
including points of probability zero. -/
def Resets (ρ : Law I) (μ : Law Y) (T : I → Y → Y) :=
  ∀ y, law ρ (fun i => T i y) = μ

def equip (A : Type) [Fintype A] [Nonempty A] : Law A := uniformOn univ univ_nonempty

theorem equip_E [Nonempty A] (f : A → ℝ) :
    E (equip A) f = (Fintype.card A:ℝ)⁻¹ * ∑ a, f a := by
  simp [E,equip,uniformOn,Finset.mul_sum]

theorem uniform_resets [Nonempty I] [Nonempty Y] {T : I → Y → Y} (ht : Translates.Uniform T) :
    Resets (equip I) (equip Y) T := by
  intro y
  apply law_ext
  intro f
  rw [E_law,equip_E,equip_E,← div_eq_inv_mul,← div_eq_inv_mul]
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm _ (Fintype.card I:ℝ)]
  exact ht y f

variable {T : I → Y → Y} {ρ : Law I} {μ : Law Y}

theorem Resets.eval (ht : Resets ρ μ T) (y : Y) (f : Y → ℝ) :
    E ρ (fun i => f (T i y)) = E μ f := by
  have h := E_law ρ (fun i => T i y) f
  rw [ht y] at h
  exact h.symm

theorem matches_pair (ht : Resets ρ μ T) {u : Y → A} {v : Y → B} :
    law (pair ρ μ) (fun z => (u z.2,v (T z.1 z.2))) = pair (law μ u) (law μ v) := by
  apply law_ext
  intro f
  simp only [E_law,E_pair]
  rw [E_swap]
  apply E_eq
  intro y _
  exact ht.eval y (fun t => f (u y,v t))

theorem given_draw (p : Law A) (q : Law B) (f : A → B → C) :
    given (pair p q) (fun z => f z.1 z.2) Prod.fst = E p (fun a => info q (f a)) := by
  have he : law (pair p q) (fun z => (z.1,f z.1 z.2)) = draw p (fun a => law q (f a)) := by
    apply law_ext
    intro w
    simp only [E_law,E_draw,E_pair]
  rw [given,joint,info,he,H_draw,info,pair,law_fst,add_sub_cancel_left]
  rfl

end LogRank.Spread
