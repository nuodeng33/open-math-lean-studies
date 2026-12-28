module

public import LogRank.SpreadMean

/-! Averaging the successful representatives removes the need for a union bound. -/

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

omit [Fintype I] [Fintype G] in
theorem in_options [AddCommGroup G] (T : I → Y → Y) (w : Y → G) (i : I) (y : Y) :
    difference T w i y ∈ options T w i := mem_image_of_mem _ (mem_univ _)

def palette (C : Finset (Word X)) (c : Word X) (w : Y → Word X) :=
  (univ.image w).image (color C c)

theorem return_count (ht : Resets ρ μ T) (C : Finset (Word X)) (c : Word X)
    (w : Y → Word X) :
    (palette C c w).card * (∑ z ∈ C, (law μ w).val z) ≤
      E ρ (fun i => ((options T w i).card:ℝ)) := by
  let P := palette C c w
  have h (a : P) : ∃ y, color C c (w y) = a.val := by
    obtain ⟨b,hb,he⟩ := mem_image.mp a.property
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact ⟨y,he⟩
  choose t he using h
  let visit (i : I) (a : P) := w (T i (t a)) ∈ C
  have hq (i : I) : (univ.filter (visit i)).card ≤ (options T w i).card := by
    apply card_le_card_of_injOn (fun a : P => difference T w i (t a))
    · exact fun a _ => in_options T w i (t a)
    intro a ha b hb h₀
    have hv := congrArg (color C c) h₀
    have ha' : w (T i (t a)) ∈ C := (mem_filter.mp ha).2
    have hb' : w (T i (t b)) ∈ C := (mem_filter.mp hb).2
    dsimp only [difference] at hv
    rw [color_add,color_add,he,he,color_equal ha',color_equal hb'] at hv
    exact Subtype.ext (add_right_cancel hv)
  have hv (a : P) : E ρ (fun i => if visit i a then 1 else 0) = ∑ z ∈ C, (law μ w).val z := by
    have hs := ht.eval (t a) (fun y => if w y ∈ C then 1 else 0)
    have h₀ := E_law μ w (fun z => if z ∈ C then 1 else 0)
    rw [← h₀] at hs
    refine hs.trans ?_
    simp only [E,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter]
  apply le_trans _ (E_le (f := fun i => ((univ.filter (visit i)).card:ℝ))
    (fun i _ => by exact_mod_cast hq i))
  have he' (i : I) : ((univ.filter (visit i)).card:ℝ) =
      ∑ a, if visit i a then (1:ℝ) else 0 := (sum_boole _ _).symm
  simp_rw [he']
  unfold E
  conv_rhs => simp only [Finset.mul_sum]
  rw [sum_comm]
  change _ ≤ ∑ a : P, E ρ (fun i => if visit i a then 1 else 0)
  simp only [hv,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact le_rfl

end LogRank.Spread
